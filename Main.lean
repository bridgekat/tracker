/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tracker
import Tracker.WorkspaceGraph
import Lake

open Lean Tracker

/-- Parsed command line: positionals and `--flag[=value]` / `--flag value` options. -/
structure Args where
  positional : Array String := #[]
  flags : Std.HashMap String String := {}

def valueFlags : List String := ["dir", "root", "roots", "under"]

def parseArgs (args : List String) : Args := Id.run do
  let mut a : Args := {}
  let mut rest := args
  while true do
    match rest with
    | [] => break
    | arg :: tl =>
      rest := tl
      if arg.startsWith "--" then
        let body := String.ofList (arg.toList.drop 2)
        match body.splitOn "=" with
        | [k, v] => a := { a with flags := a.flags.insert k v }
        | _ =>
          if valueFlags.contains body then
            match rest with
            | v :: tl' => a := { a with flags := a.flags.insert body v }; rest := tl'
            | [] => a := { a with flags := a.flags.insert body "" }
          else a := { a with flags := a.flags.insert body "" }
      else a := { a with positional := a.positional.push arg }
  return a

def usage : String := "\
tracker — progress tracker for Lean formalization projects

usage: tracker [--root DIR] [--dir DIR] [--roots A,B] [--no-exts] [--no-check] <command> [args]

  check [--force]                   make the cache fresh: import the project, resolve every id
  status [module] [--json]          counts per module, rolled up the module tree; regressions
  ready [--json]                    modules whose outside dependencies are all proved
  show <module | id>                a module's brief, or everything about one declaration
  lint                              plan errors, cycles, mismatches, deprecations, superseded fields
  graph [--under M] [--all] [--dot] the dependency graph of the planned declarations (with --all,
        [--metrics[=lines,size,…]]  of every declaration) as JSON or Graphviz DOT; --metrics
                                    adds each declaration's source lines and characters, the size
                                    of its compiled terms, and signs of how its proof reads
  graph --workspace [--under M]    declaration graph of the built Lake workspace, with package
                                    ownership and referenced Lean toolchain modules (JSON)

Modules are named by module name (Numbers.Odd), declarations by id (Numbers.IsOdd.add_odd);
either may be shortened to an unambiguous trailing part.

Every command checks first when the cache is stale, that is when the project's oleans, the root
modules or the options changed since it was written, or the plan names ids it has not resolved.

  --root DIR   project root (default: current directory)
  --dir DIR    directory of module plans (default: <root>/plans)
  --roots A,B  root modules to import (default: built Lake library modules, else the cache's)
  --no-exts    skip the imported modules' initializers; printed signatures lose their notation
  --no-check   answer from the cache as it is, even if stale"

def commands : List String := ["check", "status", "ready", "show", "lint", "graph"]

/-- Describe how to load the project's Lake configuration without resolving dependencies. -/
def projectLoadConfig (root : System.FilePath) : IO (Option Lake.LoadConfig) := do
  unless ← Lake.configFileExists (root / Lake.defaultConfigFile) do return none
  let wsDir ← IO.FS.realPath root
  let lean ← Lake.LeanInstall.get (← findSysroot) (collocated := true)
  let lakeEnv ← (Lake.Env.compute (Lake.LakeInstall.ofLean lean) lean (← Lake.findElanInstall?)).adapt
    IO.userError
  return some { wsDir, lakeEnv }

/-- Use Lake's library globs, including the default glob for each declared library root. -/
def builtLibraryModules (pkg : Lake.Package) : IO (Array Name) := do
  let mut modules : Std.HashSet Name := {}
  for lib in pkg.leanLibs do
    for mod in ← lib.getModuleArray do
      if ← mod.oleanFile.pathExists then
        modules := modules.insert mod.name
  return sortNames modules.toArray

/--
The cache to answer from, and whether a check ran for it. Fresh on disk: that one. Stale, or
`force`: a check run now, unless the plan has errors or there are no roots, in which case
`check` fails and the other commands say so and answer from what is there. `useStale` never
checks.
-/
unsafe def freshCache (root : System.FilePath) (plan : Plan) (previous : Option Cache)
    (roots : Array Name) (loadExts isCheck force useStale : Bool) (pkg : Option Lake.Package) :
    IO (Except UInt32 (Option Cache × Bool)) := do
  let stale ← staleness plan previous roots loadExts (pkg.map (·.leanLibDir))
  let mut cache := previous
  let mut ran := false
  let why := ", ".intercalate stale.toList
  if useStale then
    if previous.isSome && !stale.isEmpty then
      IO.eprintln s!"warning: the cache is stale ({why}); answering from it anyway"
  else if force || !stale.isEmpty then
    let blocked :=
      if !plan.errors.isEmpty then some "the plan has errors; run `tracker lint`"
      else if roots.isEmpty then some "no compiled library modules; run `lake build` or pass --roots A,B"
      else none
    match blocked with
    | some b =>
      if isCheck then
        for e in plan.errors do IO.eprintln s!"error: {e}"
        IO.eprintln b
        return .error 1
      let what := if previous.isNone then "missing" else s!"stale ({why})"
      IO.eprintln s!"warning: the cache is {what} and cannot be refreshed: {b}"
    | none =>
      IO.eprintln (if force then "checking" else if previous.isNone then "no cache; checking"
        else s!"cache stale ({why}); checking")
      -- This command imports once, so the environment can live until the process exits.
      let c ← runCheck plan roots loadExts previous pkg (leakEnv := true)
      writeCache root c
      cache := some c
      ran := true
      if !isCheck && !c.regressions.isEmpty then
        IO.eprintln "regressed since the previous check:"
        for r in c.regressions do IO.eprintln s!"  {r.id}: {r.before} → {r.after}"
  return .ok (cache, ran)

unsafe def run (a : Args) : IO UInt32 := do
  let root : System.FilePath := (a.flags.get? "root").getD "."
  let dir : System.FilePath := match a.flags.get? "dir" with
    | some d => d
    | none => root / "plans"
  let some cmd := a.positional[0]? | IO.println usage; return 2
  if cmd == "help" || a.flags.contains "help" then IO.println usage; return 0
  unless commands.contains cmd do
    IO.eprintln s!"unknown command '{cmd}'\n"
    IO.println usage
    return 2
  if cmd == "show" && a.positional[1]?.isNone then
    IO.eprintln "show: give a module name or an id"; return 2
  let workspace := cmd == "graph" && a.flags.contains "workspace"
  if workspace && a.flags.contains "dot" then
    IO.eprintln "graph: --workspace exports JSON"; return 2
  let previous ← readCache root
  let cfg ← projectLoadConfig root
  let pkg ← match cfg with
    | some c => (Lake.loadPackage c).toBaseIO
    | none => pure none
  if workspace && pkg.isNone then
    IO.eprintln "graph: --workspace needs a Lake configuration"; return 2
  let cachedRoots := (previous.map (·.roots)).getD #[]
  let roots ← match a.flags.get? "roots" with
    | some r =>
      let explicit := r.splitOn "," |>.filter (!·.isEmpty) |>.map String.toName |>.toArray
      pure (if explicit.isEmpty then cachedRoots else explicit)
    | none =>
      match pkg with
      | some p => if p.leanLibs.isEmpty then pure cachedRoots else builtLibraryModules p
      | none => pure cachedRoots
  let loadExts := !a.flags.contains "no-exts"
  let plan ← loadPlan dir
  let (cache?, ran) ← match ← freshCache root plan previous roots loadExts (cmd == "check")
      (a.flags.contains "force") (a.flags.contains "no-check") pkg with
    | .error code => return code
    | .ok r => pure r
  let v := mkView plan cache?
  match cmd with
  | "check" =>
    let some cache := cache? | IO.eprintln "no cache"; return 1
    let c := v.totals
    let d := v.declTotals
    let tail := if ran then s!"cache written to {cachePath root}" else "cache is fresh (--force checks anyway)"
    IO.println s!"planned declarations: {c.proved} proved, {c.stated} stated, {c.open} open, {c.wrong} wrong, {c.axioms} axioms"
    IO.println (declSummary d)
    IO.println tail
    if ran && !cache.regressions.isEmpty then
      IO.println "regressed since the previous check:"
      for r in cache.regressions do IO.println s!"  {r.id}: {r.before} → {r.after}"
    return 0
  | "status" => status v a.positional[1]? (a.flags.contains "json")
  | "ready" => ready v (a.flags.contains "json")
  | "show" =>
    let some target := a.positional[1]? | return 2
    «show» v target
  | "lint" => lint v
  | "graph" =>
    if workspace then
      let some c := cfg | return 2
      let some p := pkg | return 2
      return ← graphWorkspace v c p roots (a.flags.get? "under") (a.flags.get? "metrics")
    graph v (a.flags.get? "under") (a.flags.contains "all") (a.flags.contains "dot")
      (a.flags.get? "metrics")
  | _ => return 2

unsafe def main (argv : List String) : IO UInt32 := do
  try
    if let ["_workspace-scan", input] := argv then scanWorkspaceBatch input
    else run (parseArgs argv)
  catch e =>
    IO.eprintln s!"error: {e}"
    return 1
