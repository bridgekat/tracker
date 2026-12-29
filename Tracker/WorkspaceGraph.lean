/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tracker.Check
import Tracker.Commands
import Lake.Load.Package

open Lean System

namespace Tracker

private def workspaceCacheVersion : Nat := 4

/-- The format number of the export. A reader refuses a number it does not know, so raise it
whenever a field changes its meaning, or a reader needs a field that earlier exports lack. -/
private def workspaceFormat : Nat := 1

private structure ScanRequest where
  name : Name
  path : FilePath
  cacheFile : FilePath
  fingerprint : Array String
  parts : Array FilePath
  deriving FromJson, ToJson

/-- Each module has a name table, so repeated references occupy one small integer apiece. -/
private structure ModuleFacts where
  fingerprint : Array String
  compatible : Bool := true
  imports : Array Name := #[]
  names : Array String := #[]
  /-- Name index, visible kind (if any), referenced name indexes, and for a visible declaration
  the first of `graphMetrics`, in that order; the others are for the checked project. -/
  declarations : Array (Nat × Option String × Array Nat × Array (Option Nat)) := #[]
  deriving FromJson, ToJson

private structure Names where
  indexes : Std.HashMap String Nat := {}
  names : Array String := #[]

private def Names.intern (table : Names) (name : String) : Nat × Names :=
  if let some i := table.indexes[name]? then (i, table)
  else (table.names.size, {
    indexes := table.indexes.insert name table.names.size, names := table.names.push name })

private def artifactFingerprint (path : FilePath) (parts : Array FilePath) : IO (Array String) := do
  let hashes ← parts.mapM fun part => do
    let some hash ← oleanFingerprint part
      | throw <| IO.userError s!"missing compiled module part: {part}"
    return hash
  return #[toString workspaceCacheVersion, Lean.githash, path.toString] ++ hashes

private def prepareScan (cacheDir : FilePath) (name : Name) (path : FilePath) : IO ScanRequest := do
  let privatePart := OLeanLevel.private.adjustFileName path
  let serverPart := OLeanLevel.server.adjustFileName path
  let parts := if (← privatePart.pathExists) || (← serverPart.pathExists) then
    #[path, serverPart, privatePart] else #[path]
  let fingerprint ← artifactFingerprint path parts
  return { name, path, cacheFile := modToFilePath cacheDir name "json", fingerprint, parts }

private def readFacts (request : ScanRequest) : IO (Option ModuleFacts) := do
  unless ← request.cacheFile.pathExists do return none
  match Json.parse (← IO.FS.readFile request.cacheFile) >>= fromJson? with
  | .ok (facts : ModuleFacts) =>
    return if facts.fingerprint == request.fingerprint then some facts else none
  | .error _ => return none

private def exportedKind (id : Name) (ci : ConstantInfo) : Option String :=
  if isPrivateName id || id.isInternalDetail || id.hasMacroScopes then none
  else match ci with
    | .thmInfo _ => some "theorem"
    | .defnInfo _ | .inductInfo _ | .opaqueInfo _ => some "definition"
    | .axiomInfo _ => some "axiom"
    | _ => none

/-- The declaration ranges a module records, which are in its server and private parts. -/
private unsafe def declRangesImpl (data : ModuleData) : Std.HashMap Name DeclarationRanges := Id.run do
  let mut ranges := {}
  for (ext, entries) in data.entries do
    if ext == ``Lean.declRangeExt then
      for entry in entries do
        let (id, r) : Name × DeclarationRanges := unsafeCast entry
        ranges := ranges.insert id r
  return ranges

@[implemented_by declRangesImpl]
private opaque declRanges (data : ModuleData) : Std.HashMap Name DeclarationRanges

/-- Where the sources of the workspace and of the toolchain are. -/
private def sourcePath : IO System.SearchPath := do
  let lean := (← findSysroot) / "src" / "lean"
  return (← getSrcSearchPath) ++ [lean / "lake", lean]

private def extractFacts (sources : System.SearchPath) (request : ScanRequest) : IO ModuleFacts := do
  let parts ← readModuleDataParts request.parts
  let some (publicData, _) := parts[0]?
    | throw <| IO.userError "empty compiled module"
  if publicData.isModule && parts.size != 3 then
    throw <| IO.userError s!"missing private compiled module data for {request.name}"
  let some (data, _) := parts.back?
    | throw <| IO.userError "empty compiled module"
  let constants : Std.HashMap Name ConstantInfo :=
    data.constants.foldl (fun map ci => map.insert ci.name ci) {}
  let exported : Std.HashSet Name := publicData.constNames.foldl (·.insert ·) {}
  let ranges := declRanges data
  let starts := (← sourceText sources request.name).map lineStarts
  let mut table : Names := {}
  let mut declarations := #[]
  for ci in data.constants do
    let (id, table') := table.intern ci.name.toString
    table := table'
    let kind := if exported.contains ci.name then exportedKind ci.name ci else none
    let mut refs := #[]
    for ref in Reach.usedConstants (fun n => constants[n]?) ci do
      let (refId, table') := table.intern ref.toString
      table := table'
      refs := refs.push refId
    let metrics := if kind.isNone then #[] else
      let (lines, chars) := match ranges[ci.name]? with
        | some r => let (l, c) := rangeMetrics starts r.range; (some l, c)
        | none => (none, none)
      #[lines, chars, some (termSize (constants[·]?) ci.name),
        if ci.isTheorem then some (statementKey ci) else none]
    declarations := declarations.push (id, kind, refs, metrics)
  return {
    fingerprint := request.fingerprint, imports := data.imports.map (·.module)
    names := table.names, declarations }

private def scanModule (sources : System.SearchPath) (request : ScanRequest) : IO Unit := do
  let facts ← try extractFacts sources request catch e =>
    if e.toString.endsWith "incompatible header" then
      pure { fingerprint := request.fingerprint, compatible := false }
    else throw e
  unless (← artifactFingerprint request.path request.parts) == request.fingerprint do
    throw <| IO.userError s!"{request.name} was rebuilt during graph extraction; rerun the export"
  let path := request.cacheFile
  if let some dir := path.parent then IO.FS.createDirAll dir
  let tmp := path.addExtension s!"{← IO.Process.getPID}.tmp"
  try
    IO.FS.writeFile tmp (toJson facts).compress
    IO.FS.rename tmp path
  finally
    if ← tmp.pathExists then IO.FS.removeFile tmp

/-- The scanner runs in a short-lived process. Its compiled regions can all be reclaimed on exit. -/
def scanWorkspaceBatch (input : FilePath) : IO UInt32 := do
  let json ← IO.FS.readFile input
  let .ok (requests : Array ScanRequest) := Json.parse json >>= fromJson?
    | throw <| IO.userError "invalid workspace scan request"
  let sources ← sourcePath
  for request in requests do
    try scanModule sources request
    catch e => throw <| IO.userError s!"{request.name}: {e}"
  return 0

private def scanBatch (requests : Array ScanRequest) : IO Unit := do
  if requests.isEmpty then return
  IO.FS.withTempFile fun handle input => do
    handle.putStr (toJson requests).compress
    handle.flush
    let output ← IO.Process.output {
      cmd := (← IO.appPath).toString
      args := #["_workspace-scan", input.toString] }
    unless output.exitCode == 0 do
      throw <| IO.userError s!"workspace scanner exited with code {output.exitCode}: {output.stderr.trimAscii}"

private structure PackageRow where
  name : String
  project : Bool := false
  toolchain : Bool := false
  deriving ToJson

private structure Inventory where
  packages : Array PackageRow
  /-- The expected artifact and package for each locally built library module. -/
  seeds : Std.HashMap Name (FilePath × Nat)
  /-- Package ownership for imports that Lake's library globs do not enumerate. -/
  libDirs : Std.HashMap FilePath Nat

private def localDependencyDir (pkg : Lake.Package) (packagesDir : FilePath)
    (entry : Lake.PackageEntry) : FilePath :=
  let installed := packagesDir / entry.dirName
  match entry.src with
  | .path dir copy => pkg.dir / (if copy then installed else dir)
  | .git _ _ _ subDir => pkg.dir / (subDir.map (installed / ·) |>.getD installed)

private def addPackage (inventory : Inventory) (pkg : Lake.Package) (idx : Nat) : IO Inventory := do
  unless ← pkg.leanLibDir.isDir do return inventory
  let libDir ← IO.FS.realPath pkg.leanLibDir
  let mut seeds := inventory.seeds
  for lib in pkg.leanLibs do
    for mod in ← lib.getModuleArray do
      unless seeds.contains mod.name do
        if ← mod.oleanFile.pathExists then
          seeds := seeds.insert mod.name (modToFilePath libDir mod.name "olean", idx)
  return { inventory with seeds, libDirs := inventory.libDirs.insert libDir idx }

/-- Use the existing manifest and local configurations. Loading a whole Lake workspace could
materialize dependencies, which is unnecessary for an export of the current build. -/
private def loadInventory (cfg : Lake.LoadConfig) (pkg : Lake.Package)
    (cacheDir : FilePath) : IO (Inventory × Array FilePath) := do
  let manifest ← Lake.Manifest.load? pkg.manifestFile
  let packagesDir := (manifest >>= (·.packagesDir?)).getD pkg.relPkgsDir
  let overrides ← Lake.Manifest.tryLoadEntries (pkg.lakeDir / "package-overrides.json")
  let entries := overrides.foldl (fun entries override =>
    if entries.any (·.name == override.name) then
      entries.map (fun entry => if entry.name == override.name then override else entry)
    else entries) ((manifest.map (·.packages)).getD #[])
  let packages := #[{ name := pkg.baseName.toString, project := true }] ++
    (entries.map fun entry => { name := entry.name.toString }) ++
    #[{ name := "Lean toolchain", toolchain := true }]
  let mut inventory ← addPackage
    { packages, seeds := {}, libDirs := {} } pkg 0
  let mut dirs := #[pkg.leanLibDir]
  for i in [:entries.size] do
    let entry := entries[i]!
    let dir := localDependencyDir pkg packagesDir entry
    unless ← dir.isDir do continue
    let resolved ← IO.FS.realPath dir
    -- Keep any locally elaborated dependency configs out of Lake's own workspace cache.
    let some dep ← (Lake.loadPackage {
      cfg with
      wsDir := cacheDir
      pkgIdx := i + 1
      pkgDir := resolved
      pkgName := entry.name
      relConfigFile := entry.configFile
      configFile := resolved / entry.configFile
      scope := entry.scope }).toBaseIO
      | throw <| IO.userError s!"could not load the local Lake package {entry.name}"
    inventory ← addPackage inventory dep (i + 1)
    dirs := dirs.push dep.leanLibDir
  return (inventory, dirs)

private structure CompiledDecl where
  module : Name
  kind : Option String
  refs : Array Nat
  metrics : Array (Option Nat)

private structure CompiledGraph where
  names : Names := {}
  constants : Std.HashMap Nat CompiledDecl := {}
  /-- The package for each compiled module, with the toolchain represented by its own row. -/
  modules : Std.HashMap Name Nat := {}
  incompatible : Array (Name × Nat) := #[]

private def CompiledGraph.add (graph : CompiledGraph) (name : Name) (owner : Nat)
    (facts : ModuleFacts) : CompiledGraph := Id.run do
  unless facts.compatible do
    return { graph with incompatible := graph.incompatible.push (name, owner) }
  let mut table := graph.names
  let mut indexes := #[]
  for raw in facts.names do
    let (idx, updated) := table.intern raw
    indexes := indexes.push idx
    table := updated
  let mut constants := graph.constants
  for (id, kind, refs, metrics) in facts.declarations do
    constants := constants.insert indexes[id]! {
      module := name
      kind, metrics
      refs := refs.map (fun ref => indexes[ref]!) }
  return { graph with names := table, constants, modules := graph.modules.insert name owner }

private def importArtifact (inventory : Inventory) (toolchainDir : FilePath) (name : Name) :
    IO (FilePath × Nat) := do
  let path ← findOLean name
  let mut dir := path
  for _ in name.components do dir := dir.parent.getD dir
  dir ← IO.FS.realPath dir
  if let some owner := inventory.libDirs[dir]? then
    return (modToFilePath dir name "olean", owner)
  let toolchain := inventory.packages.size - 1
  unless dir == toolchainDir do
    throw <| IO.userError s!"{name} resolves outside the Lake workspace and Lean toolchain: {path}"
  return (modToFilePath dir name "olean", toolchain)

private def collectFacts (inventory : Inventory) (cacheDir toolchainDir : FilePath)
    (roots : Array Name) : IO CompiledGraph := do
  let mut pending := sortNames (inventory.seeds.keysArray ++ roots)
  let mut seen : Std.HashSet Name := {}
  let mut graph : CompiledGraph := {}
  let mut scanned := 0
  let mut reused := 0
  let batchSize := 64
  while !pending.isEmpty do
    let mut imports := #[]
    for offset in [0:pending.size:batchSize] do
      let mut misses := #[]
      for name in pending.extract offset (offset + batchSize) do
        if seen.contains name then continue
        seen := seen.insert name
        let (path, owner) ← match inventory.seeds[name]? with
          | some seed => pure seed
          | none => importArtifact inventory toolchainDir name
        let request ← prepareScan cacheDir name path
        if let some facts ← readFacts request then
          graph := graph.add name owner facts
          imports := imports ++ facts.imports
          reused := reused + 1
        else
          misses := misses.push (request, owner)
      scanBatch (misses.map (·.1))
      for (request, owner) in misses do
        let some facts ← readFacts request
          | throw <| IO.userError s!"missing or changed workspace scan result for {request.name}"
        graph := graph.add request.name owner facts
        imports := imports ++ facts.imports
        scanned := scanned + 1
    pending := sortNames (imports.foldl (init := ({} : Std.HashSet Name)) fun set name =>
      if seen.contains name then set else set.insert name).toArray
  IO.eprintln s!"workspace graph: scanned {scanned} modules, reused {reused}"
  unless graph.incompatible.isEmpty do
    let first := ", ".intercalate (graph.incompatible.toList.take 3 |>.map (·.1.toString))
    IO.eprintln s!"warning: skipped {graph.incompatible.size} module(s) built with incompatible artifacts ({first})"
  return graph

private structure GraphModule where
  package : Nat
  compiled : Bool := false
  deriving Inhabited

private def graphModules (v : View) (g : CompiledGraph) : Std.HashMap Name GraphModule := Id.run do
  let mut modules := g.modules.fold (init := {}) fun modules name owner =>
    modules.insert name { package := owner, compiled := true }
  for name in v.modules do
    unless modules.contains name do modules := modules.insert name { package := 0 }
  for (name, m) in modules.toArray do
    let mut parent := name.getPrefix
    while !parent.isAnonymous do
      unless modules.contains parent do
        modules := modules.insert parent { package := m.package }
      parent := parent.getPrefix
  return modules

private structure ExportDecl where
  id : String
  module : Name
  compiled : Option Nat := none
  projectId : Option Name := none
  kind : Option String := none
  deriving Inhabited

private def selectNodes (v : View) (g : CompiledGraph) (modules : Std.HashMap Name GraphModule) :
    Array ExportDecl := Id.run do
  let projectIds := (allIds v).foldl (init := ({} : Std.HashMap String Name)) fun ids id =>
    ids.insert id.toString id
  let mut nodes := #[]
  let mut added : Std.HashSet String := {}
  for (i, ci) in g.constants.toArray do
    let id := g.names.names[i]!
    let projectId := projectIds[id]?
    let inProject := g.modules[ci.module]? == some 0
    let checked := inProject && v.moduleExists ci.module && (v.cache.any (·.loadExts))
    if projectId.isNone && (ci.kind.isNone || checked) then continue
    nodes := nodes.push { id, module := ci.module, compiled := some i, projectId, kind := ci.kind }
    added := added.insert id
  for (raw, id) in projectIds.toArray do
    unless added.contains raw do
      if let some m := v.moduleOf? id then
        nodes := nodes.push { id := raw, module := m, projectId := some id }
  return (nodes.filter (fun n => modules.contains n.module)).qsort (·.id < ·.id)

/-- Follow omitted constants until a declaration is reached. Avoid cycling through generated
constants and keep intermediate results shared across the exported rows. -/
private partial def throughHidden (g : CompiledGraph) (visible : Std.HashSet Nat) (i : Nat) :
    StateM (Std.HashMap Nat (Array Nat)) (Array Nat) := do
  if let some refs := (← get)[i]? then return refs
  let some ci := g.constants[i]? | return #[]
  modify (·.insert i #[])
  let mut out : Std.HashSet Nat := {}
  for ref in ci.refs do
    if visible.contains ref then out := out.insert ref
    else out := out.insertMany (← throughHidden g visible ref)
  let refs := out.toArray
  modify (·.insert i refs)
  return refs

private def writeWorkspace (v : View) (g : CompiledGraph) (packages : Array PackageRow)
    (modules : Std.HashMap Name GraphModule) (allNodes : Array ExportDecl)
    (metrics : List String) (under : Option Name) : IO Unit := do
  let includes := fun m => under.all (·.isPrefixOf m)
  let moduleNames := sortNames (modules.keysArray.filter includes)
  let moduleIndex : Std.HashMap Name Nat :=
    moduleNames.foldl (fun index m => index.insert m index.size) {}
  let nodes := allNodes.filter (fun n => includes n.module)
  let visible : Std.HashSet Nat := allNodes.foldl
    (fun set node => node.compiled.map (set.insert ·) |>.getD set) {}
  let nodeIndex : Std.HashMap String Nat :=
    nodes.foldl (fun index node => index.insert node.id index.size) {}
  let packageCounts : Array Nat := g.modules.fold (init := Array.replicate packages.size 0)
    fun counts _ owner => counts.modify owner (· + 1)
  let incompatibleCounts := g.incompatible.foldl (init := Array.replicate packages.size 0)
    fun counts (_, owner) => counts.modify owner (· + 1)
  let packagesJson := packages.mapIdx fun i pkg =>
    let json := (toJson pkg).setObjVal! "compiledModules" (toJson packageCounts[i]!)
    if incompatibleCounts[i]! == 0 then json
    else json.setObjVal! "incompatibleModules" (toJson incompatibleCounts[i]!)
  let modulesJson := moduleNames.map fun m =>
    let info := modules[m]!
    let parent := m.getPrefix
    let parentIndex := if (modules[parent]?.map (·.package)) == some info.package
      then moduleIndex[parent]? else none
    objOmitting <| [
      ("name", some (toJson m.toString)), ("package", some (toJson info.package)),
      ("parent", parentIndex.map toJson),
      ("exists", if info.compiled then some (toJson true) else none)] ++
      (if info.package == 0 then graphModuleFields v m else [])
  let out ← IO.getStdout
  out.putStr (s!"\{\"format\":{workspaceFormat},\"packages\":" ++ (toJson packagesJson).compress ++
    ",\"modules\":" ++ (toJson modulesJson).compress ++ ",\"nodes\":[")
  let mut memo : Std.HashMap Nat (Array Nat) := {}
  for i in [:nodes.size] do
    let node := nodes[i]!
    let mut deps : Std.HashSet Nat := {}
    if let some ci := node.compiled >>= (g.constants[·]?) then
      for ref in ci.refs do
        if visible.contains ref then deps := deps.insert ref
        else
          let (targets, next) := (throughHidden g visible ref).run memo
          memo := next
          deps := deps.insertMany targets
    let indexes := deps.toArray.filterMap (fun ref => nodeIndex[g.names.names[ref]!]?)
    let indexes := (indexes.filter (· != i)).qsort (· < ·)
    let suggested := ((node.projectId >>= v.plan.node?).map (·.deps)).getD #[]
    let suggested := (suggested.filterMap (fun id => nodeIndex[id.toString]?)).qsort (· < ·)
    let fields := match node.projectId with
      | some id => graphNodeFields v id metrics
      | none =>
        let values := ((node.compiled >>= (g.constants[·]?)).map (·.metrics)).getD #[]
        ("kind", node.kind.map toJson) :: (graphMetrics.zipIdx.filterMap fun ((k, _), i) =>
          if metrics.contains k then some (k, (values[i]?.join).map toJson) else none)
    let row := objOmitting <| [
      ("id", some (toJson node.id)), ("module", (moduleIndex[node.module]?).map toJson),
      ("deps", (nonEmpty? indexes).map toJson), ("suggested", (nonEmpty? suggested).map toJson)] ++ fields
    if i > 0 then out.putStr ","
    out.putStr row.compress
  out.putStrLn "]}"

def graphWorkspace (v : View) (cfg : Lake.LoadConfig) (pkg : Lake.Package)
    (roots : Array Name) (under? metrics? : Option String) : IO UInt32 := do
  let some metrics ← parseGraphMetrics metrics? | return 2
  let cacheDir := pkg.lakeDir / "tracker" / "workspace"
  let (inventory, dirs) ← loadInventory cfg pkg cacheDir
  let sysroot ← findSysroot
  initSearchPath sysroot [pkg.leanLibDir]
  searchPathRef.modify (· ++ dirs.toList)
  let toolchainDir ← IO.FS.realPath (← getLibDir sysroot)
  let graph ← collectFacts inventory (cacheDir / "modules") toolchainDir roots
  let modules := graphModules v graph
  let mut under := none
  if let some target := under? then
    let some name ← resolveModuleName (sortNames modules.keysArray) target | return 1
    under := some name
  let nodes := selectNodes v graph modules
  writeWorkspace v graph inventory.packages modules nodes metrics under
  return 0

end Tracker
