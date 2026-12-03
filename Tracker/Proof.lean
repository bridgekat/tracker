/-
Copyright (c) 2026 Great Bay University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Class

/-!
# Signs in a proof

What the compiled proof of a theorem says about how it reads: how many facts a reader must hold in
mind at once (`load`), the named steps nothing uses (`unusedSteps`), the hypotheses nothing uses
(`unusedHyps`), and a key that two theorems with the same statement share (`statementKey`). They
are signs to look at, and not a judgement of the proof.

A name counts as the author's when the source text of its module contains it as a word. Tactics
invent others, such as `e'_2`.
-/

open Lean

namespace Tracker

/-- The words of a source text: its maximal runs of identifier characters, and `this`, which a
`have` without a name introduces. -/
def sourceWords (text : String) : Std.HashSet String := Id.run do
  let mut words : Std.HashSet String := ({} : Std.HashSet String).insert "this"
  let mut word := ""
  for c in text.toList do
    if isIdRest c then word := word.push c
    else if !word.isEmpty then
      words := words.insert word
      word := ""
  return if word.isEmpty then words else words.insert word

private def written (words : Std.HashSet String) (n : Name) : Bool :=
  !n.hasMacroScopes && words.contains n.toString

/-- Whether nothing using this name is worth a look: the author wrote it, and did not mark it as
unused with a leading underscore. -/
private def meantForUse (words : Std.HashSet String) (n : Name) : Bool :=
  !n.isInternal && written words n

/-- The distinct subterms of terms. -/
def subterms (es : Array Expr) : Std.HashSet Expr := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut todo := es
  while true do
    let some e := todo.back? | break
    todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    match e with
    | .app f a => todo := todo.push a |>.push f
    | .lam _ t b _ | .forallE _ t b _ => todo := todo.push b |>.push t
    | .letE _ t v b _ => todo := todo.push b |>.push v |>.push t
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return seen

/-- A key that two statements share when they are the same up to the names of their variables and
universes: the hash Lean keeps of the term, and above it the term's size, which hashes that agree
by chance do not share. It is below `2 ^ 53`, so that JSON readers keep it exact. -/
def statementKey (ci : ConstantInfo) : Nat :=
  let us := ci.levelParams
  let type := ci.type.instantiateLevelParams us (us.zipIdx.map fun (_, i) => .param (.num `u i))
  ((subterms #[type]).size % 2 ^ 20) * 2 ^ 32 + type.hash.toNat % 2 ^ 32

/-- The named steps (`have`) of a proof that nothing after them uses. -/
def unusedSteps (words : Std.HashSet String) (proof : Expr) : Nat :=
  (subterms #[proof]).fold (init := 0) fun n e => match e with
    | .letE x _ _ b true => if !b.hasLooseBVar 0 && meantForUse words x then n + 1 else n
    | _ => n

/-- The named parameters of a theorem that neither its proof nor the rest of its statement uses. -/
def unusedHyps (words : Std.HashSet String) (type proof : Expr) : Nat :=
  match type, proof with
  | .mdata _ t, p => unusedHyps words t p
  | t, .mdata _ p => unusedHyps words t p
  | .forallE x _ t _, .lam _ _ p _ =>
    let rest := unusedHyps words t p
    if !t.hasLooseBVar 0 && !p.hasLooseBVar 0 && meantForUse words x then rest + 1 else rest
  | _, _ => 0

namespace Load

/-! Sets of bound variables are the bits of a `Nat`, by de Bruijn index. -/

private partial def count (set : Nat) (n : Nat := 0) : Nat :=
  if set == 0 then n else count (set &&& (set - 1)) (n + 1)

private structure Memo where
  loose : Std.HashMap Expr Nat := {}
  most : Std.HashMap (Expr × Nat × Nat × Nat) Nat := {}

private abbrev M := ReaderT (Environment × Std.HashSet String) (StateRefT Memo IO)

/-- The loose variables of a term. -/
private partial def loose (e : Expr) : M Nat := do
  if e.looseBVarRange == 0 then return 0
  if let .bvar i := e then return 1 <<< i
  if let some s := (← get).loose[e]? then return s
  let s ← match e with
    | .app f a => pure ((← loose f) ||| (← loose a))
    | .lam _ t b _ | .forallE _ t b _ => pure ((← loose t) ||| ((← loose b) >>> 1))
    | .letE _ t v b _ => pure ((← loose t) ||| (← loose v) ||| ((← loose b) >>> 1))
    | .mdata _ b | .proj _ _ b => loose b
    | _ => pure 0
  modify fun m => { m with loose := m.loose.insert e s }
  return s

/-- Whether a variable of this type is a predicate, so that what it is applied to is a fact. -/
private partial def endsInProp : Expr → Bool
  | .forallE _ _ b _ | .mdata _ b => endsInProp b
  | .sort l => l.normalize.isZero
  | _ => false

/-- Whether a type is a proposition, by the declared type of its head and without reduction.
`preds` are the variables that are predicates. -/
private partial def isFact (env : Environment) (t : Expr) (preds : Nat) : Bool := Id.run do
  match t with
  | .forallE _ _ b _ | .letE _ _ _ b _ => isFact env b (preds <<< 1)
  | .mdata _ b => isFact env b preds
  | _ => match t.getAppFn with
    | .bvar i => preds.testBit i
    | .lam .. => isFact env t.headBeta preds
    | .const c us =>
      let some ci := env.find? c | return false
      let args := t.getAppArgs
      let mut type := ci.type.instantiateLevelParams ci.levelParams us
      let mut k := 0
      while k < args.size do
        match type with
        | .forallE _ _ b _ => type := b; k := k + 1
        | .mdata _ b => type := b
        | _ => return false
      match type.instantiateRevRange 0 k args with
      | .sort l => l.normalize.isZero
      | _ => false
    | _ => false

private partial def isInstance (env : Environment) : Expr → Bool
  | .forallE _ _ b _ | .mdata _ b => isInstance env b
  | t => t.getAppFn.constName?.any (isClass env)

mutual
/-- The most facts alive at one point of `e`, when those in `after` are still needed after it. -/
private partial def most (e : Expr) (after facts preds : Nat) : M Nat := do
  let s ← loose e
  let inside := after &&& s
  return count (after ^^^ inside) + (← mostOf e inside (facts &&& s) (preds &&& s))

/-- The same for an `after` among the loose variables of `e`, which is what the memo shares. -/
private partial def mostOf (e : Expr) (after facts preds : Nat) : M Nat := do
  match e with
  | .app .. | .lam .. | .letE .. | .mdata .. | .proj .. => pure ()
  | _ => return count after
  if let some n := (← get).most[(e, after, facts, preds)]? then return n
  if (← get).most.size > 20000000 then throw <| IO.userError "the proof term is too large"
  let (env, words) ← read
  let fact (x : Name) (t : Expr) (bi : BinderInfo) : Nat :=
    if bi != .instImplicit && written words x && !isInstance env t && isFact env t preds then 1 else 0
  let pred (t : Expr) : Nat := if endsInProp t then 1 else 0
  let within ← match e with
    | .app f a =>
      let first (x y : Expr) : M Nat := do
        return max (← most x (after ||| ((← loose y) &&& facts)) facts preds) (← most y after facts preds)
      pure (min (← first f a) (← first a f))
    | .lam x t b bi => most b (after <<< 1) ((facts <<< 1) ||| fact x t bi) ((preds <<< 1) ||| pred t)
    | .letE x t v b _ =>
      pure (max (← most v (after ||| (((← loose b) >>> 1) &&& facts)) facts preds)
        (← most b (after <<< 1) ((facts <<< 1) ||| fact x t .default) ((preds <<< 1) ||| pred t)))
    | .mdata _ b | .proj _ _ b => mostOf b after facts preds
    | _ => pure 0
  let n := max (count ((← loose e) &&& facts)) within
  modify fun m => { m with most := m.most.insert (e, after, facts, preds) n }
  return n
end

end Load

/--
The load of a proof: the most facts a reader must hold in mind at one point of it. A fact is a
hypothesis, an assumption or a named step with a name the author wrote; it is alive from where it
is introduced to its last use. Objects, instances and what is inside types do not count. A step
comes before what it is for, as in the source. The order of a function and its argument is the
reader's, so the one that needs fewer facts is taken. None for a term beyond the memo's limit.
-/
def load (env : Environment) (words : Std.HashSet String) (proof : Expr) : IO (Option Nat) := do
  try return some (← ((Load.most proof 0 0 0).run (env, words)).run' {})
  catch _ => return none

structure ProofSigns where
  load : Option Nat := none
  unusedSteps : Option Nat := none
  unusedHyps : Option Nat := none

/-- What the proof of a theorem says; `words` are the `sourceWords` of its module. -/
def proofSigns (env : Environment) (words : Std.HashSet String) (t : TheoremVal) : IO ProofSigns :=
  return {
    load := ← load env words t.value
    unusedSteps := some (unusedSteps words t.value)
    unusedHyps := some (unusedHyps words t.type t.value) }

end Tracker
