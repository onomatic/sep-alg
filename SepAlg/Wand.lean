import SepAlg.Quantale
import SepAlg.Cancel
import Mathlib.Order.Heyting.Basic

/-!
# Introducing residuals

The tactic `residuate` turns a goal `a ≤ res b c` into `op b a ≤ c`, for any residual `res` of
a binary operator `op`, that is, whenever

    a ≤ res b c ↔ op b a ≤ c.

This is the class `Residuated res op`. In separation logic the tactic is available as
`sep_wand` (`SepAlg.Tactic`). Instances:

* the magic wand, and in general the residual `b ⊸ c` of a proto-quantale (`bres_galois`);
* Heyting implication `b ⇨ c` against `⊓` (`le_himp_iff'`).

Together with `ac_cancel` this gives the two moves of `sep_solve`: cancellation is
monotonicity of `op`, and wand introduction is the residuation adjunction.

The tactic `res_mp` uses the adjunction the other way, to eliminate a residual on the left:
modus ponens. For an associative, commutative, monotone `op`, a goal `op (res b c) F ≤ r`
follows from `F ≤ op b (res c r)` (`Residuated.res_mp`): what the residual needs, `b`, is found
in the rest, and what it gives, `c`, goes on beside it. `res_mp` finds the residual among the
factors on the left, cancels `b` against the rest, and puts `c` back on the left. In separation
logic it is `sep_mp`: a wand among the resources is used. With Heyting implication it is modus
ponens in context.
-/

namespace SepAlg

/-- `res` is the residual of `op`: `a ≤ res b c ↔ op b a ≤ c`. -/
class Residuated {α : Type*} [Preorder α] (res : α → α → α) (op : outParam (α → α → α)) :
    Prop where
  le_res_iff {a b c : α} : a ≤ res b c ↔ op b a ≤ c

theorem Residuated.le_res_of {α : Type*} [Preorder α] {res op : α → α → α} [Residuated res op]
    {a b c : α} (h : op b a ≤ c) : a ≤ res b c :=
  Residuated.le_res_iff.mpr h

/-- Modus ponens for a residual on the left: its premise `b` from the rest `F`, beside a
residual from its conclusion `c` to the goal. The rule of `res_mp`. -/
theorem Residuated.res_mp {α : Type*} [Preorder α] {res op : α → α → α} [Residuated res op]
    [MonoOp op] [Std.Associative op] [Std.Commutative op] {b c F r : α}
    (h : F ≤ op b (res c r)) : op (res b c) F ≤ r :=
  calc op (res b c) F ≤ op (res b c) (op b (res c r)) := MonoOp.mono le_rfl h
    _ = op (op b (res b c)) (res c r) := by
      rw [← Std.Associative.assoc (op := op), Std.Commutative.comm (op := op) (res b c) b]
    _ ≤ op c (res c r) := MonoOp.mono (Residuated.le_res_iff.mp le_rfl) le_rfl
    _ ≤ r := Residuated.le_res_iff.mp le_rfl

/-- Modus ponens with the premise from chosen factors `G`: the conclusion `c` goes on beside the
rest `F`. The rule of `res_mp … using [g₁, …]`. -/
theorem Residuated.res_mp_split {α : Type*} [Preorder α] {res op : α → α → α}
    [Residuated res op] [MonoOp op] [Std.Associative op] [Std.Commutative op] {b c G F r : α}
    (hG : G ≤ b) (h : op c F ≤ r) : op (res b c) (op G F) ≤ r :=
  calc op (res b c) (op G F) ≤ op (res b c) (op b F) := MonoOp.mono le_rfl (MonoOp.mono hG le_rfl)
    _ = op (op b (res b c)) F := by
      rw [← Std.Associative.assoc (op := op), Std.Commutative.comm (op := op) (res b c) b]
    _ ≤ op c F := MonoOp.mono (Residuated.le_res_iff.mp le_rfl) le_rfl
    _ ≤ r := h

/-- `Residuated.res_mp_split` with nothing else left. -/
theorem Residuated.res_mp_split₀ {α : Type*} [Preorder α] {res op : α → α → α}
    [Residuated res op] [MonoOp op] [Std.Commutative op] {b c G r : α}
    (hG : G ≤ b) (h : c ≤ r) : op (res b c) G ≤ r :=
  calc op (res b c) G ≤ op (res b c) b := MonoOp.mono le_rfl hG
    _ = op b (res b c) := Std.Commutative.comm (op := op) _ _
    _ ≤ c := Residuated.le_res_iff.mp le_rfl
    _ ≤ r := h

/-- The residual of a proto-quantale, in particular the magic wand. -/
instance Residuated.bres {α : Type*} [Mul α] [CompleteLattice α] [IsProtoQuantale α] :
    Residuated (α := α) bres (· * ·) :=
  ⟨bres_galois.symm⟩

/-- Heyting implication is the residual of `⊓`. -/
instance Residuated.himp {α : Type*} [GeneralizedHeytingAlgebra α] :
    Residuated (α := α) (· ⇨ ·) (· ⊓ ·) :=
  ⟨le_himp_iff'⟩

namespace Wand

open Lean Meta Elab Tactic

/-- Turn `a ≤ res b c` into `op b a ≤ c`, for a residual `res` of `op`. -/
syntax (name := residuate) "residuate" : tactic

elab_rules : tactic
  | `(tactic| residuate) => do
    let g ← getMainGoal
    g.withContext do
      let tgt ← instantiateMVars (← g.getType)
      let some (α, a, rhs) := tgt.le? | throwError "residuate: goal is not of the form `_ ≤ _`"
      unless rhs.isApp && rhs.appFn!.isApp do
        throwError "residuate: the right-hand side is not a residual{indentExpr rhs}"
      let res := rhs.appFn!.appFn!
      let b := rhs.appFn!.appArg!
      let c := rhs.appArg!
      unless ← isDefEq (← inferType res) (← mkArrow α (← mkArrow α α)) do
        throwError "residuate: the right-hand side is not a residual{indentExpr rhs}"
      let op ← mkFreshExprMVar (← mkArrow α (← mkArrow α α))
      let some _ ← synthInstance? (← mkAppM ``Residuated #[res, op]) |
        throwError "residuate: no `Residuated` instance for{indentExpr res}"
      let op ← instantiateMVars op
      let newGoal ← mkFreshExprSyntheticOpaqueMVar
        (← mkAppM ``LE.le #[(mkApp2 op b a).headBeta, c])
      g.assign (← mkAppOptM ``Residuated.le_res_of
        #[none, none, res, op, none, a, b, c, newGoal])
      replaceMainGoal [newGoal.mvarId!]

open Cancel

/-- If `w` is a residual `res b c` of `op` (or of some operator, when `op` is not yet known):
`res`, `b`, `c` and the operator. -/
def residual? (α w : Expr) (op? : Option Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  unless w.isApp && w.appFn!.isApp do return none
  let res := w.appFn!.appFn!
  unless ← isDefEq (← inferType res) (← mkArrow α (← mkArrow α α)) do return none
  let s ← saveState
  let op ← mkFreshExprMVar (← mkArrow α (← mkArrow α α))
  let some _ ← synthInstance? (← mkAppM ``Residuated #[res, op]) | s.restore; return none
  let op ← instantiateMVars op
  if let some op' := op? then
    unless ← withNewMCtxDepth <| withReducibleAndInstances <| isDefEq op op' do
      s.restore; return none
  return some (res, w.appFn!.appArg!, w.appArg!, op)

/-- Whether every factor of `p` is among `fs`. -/
def available (op p : Expr) (fs : Array Expr) : MetaM Bool := do
  for f in ← factors op p do
    let s ← saveState
    let found ← fs.anyM fun g => withReducible (isDefEq f g)
    s.restore
    unless found do return false
  return true

/-- Arguments of `res_mp` and `sep_mp`: a pattern choosing the residual, the factors giving its
premise, and a name for its conclusion. -/
syntax resMpArgs := (ppSpace colGt term:max)? (" using " "[" term,* "]")? (" as " ident)?

/-- `res_mp` uses a residual `res b c` among the factors on the left of the goal: `b` is
cancelled against the other factors, and `c` joins them. So `op b (op (res b c) F) ≤ r`
becomes `op c F ≤ r`. When only part of `b` is found, the goal is left as
`F ≤ op b' (res c r)`, with `b'` the part not found.

* `res_mp p` uses the first residual matching the pattern `p`, a name among them: `res_mp h`
  for one named `h ∷ _`. Without a pattern, the first residual whose premise is wholly among
  the other factors is used, and otherwise the first.
* `res_mp … using [p₁, …]` gives the premise from the factors matching `p₁, …` only, as Iris's
  `iApply ("H" with "[H1 H2]")` does: the goal `op c F ≤ r` with the rest `F`, and the premise
  `G ≤ b` for the chosen `G` if it is not closed by cancellation.
* `res_mp … as q` names the conclusion: `q ∷ c`. -/
syntax (name := resMp) "res_mp" resMpArgs : tactic

/-- Elaborate a pattern for a factor: an identifier `x` stands for the factor named `x`. -/
def elabFactorPattern (stx : Term) (α : Expr) : TacticM Expr := do
  if stx.raw.isIdent && ((← getLCtx).findFromUserName? stx.raw.getId).isNone then
    let n := toString stx.raw.getId
    let hole ← mkFreshExprMVar α
    return ← mkAppM ``named #[mkStrLit n, hole]
  Term.withoutErrToSorry <| elabTerm stx (some α) (mayPostpone := true)

elab_rules : tactic
  | `(tactic| res_mp $[$pat]? $[using [$qs,*]]? $[as $x]?) => withMainContext do
    let g ← getMainGoal
    let tgt ← instantiateMVars (← g.getType)
    let some (α, lhs, rhs) := tgt.le? | throwError "res_mp: goal is not of the form `_ ≤ _`"
    let lhsOp ← monoOpOf? α lhs
    let ls ← match lhsOp with
      | some op => factors op lhs
      | none => pure #[lhs]
    let mut cands : Array (Nat × Expr × Expr × Expr × Expr) := #[]
    for i in [0:ls.size] do
      if let some (res, b, c, op) ← residual? α (Named.strip ls[i]!) lhsOp then
        cands := cands.push (i, res, b, c, op)
    if cands.isEmpty then throwError "res_mp: no residual among the factors of{indentExpr lhs}"
    let pick ← match pat with
      | some p => do
        let pe ← elabFactorPattern p α
        let some c ← cands.findM? fun (i, _) => do
            let s ← saveState
            if ← Named.matchNamed pe ls[i]! then return true
            s.restore; return false |
          if let some (n, body) := Named.namedParts? (← instantiateMVars pe) then
            if body.isMVar then throwError "res_mp: no residual named `{n}`"
          throwError "res_mp: no residual matches{indentExpr pe}"
        pure c
      | none => do
        let avail ← cands.findM? fun (i, _, b, _, op) =>
          available op b (ls.toList.eraseIdx i).toArray
        pure (avail.getD cands[0]!)
    let (i, res, b, c, op) := pick
    let c ← match x with
      | some x => mkAppM ``named #[mkStrLit (toString x.getId), c]
      | none => pure c
    let w := ls[i]!
    let op' := lhsOp.getD op
    let others := (ls.toList.eraseIdx i).toArray
    match qs with
    | none =>
      let rest ← match others.toList with
        | [] => do
          let some u ← unitOf? α op | throwError "res_mp: the operator has no unit"
          pure u
        | os => pure (fold op' os)
      let hl ← proveAC (← mkEq lhs (mkApp2 op w rest).headBeta)
      let newGoal ← mkFreshExprSyntheticOpaqueMVar
        (← mkAppM ``LE.le #[rest, (mkApp2 op b (mkApp2 res c rhs)).headBeta])
      let h ← mkAppOptM ``Residuated.res_mp
        #[α, none, res, op, none, none, none, none, b, c, rest, rhs, newGoal]
      g.assign (← mkAppM ``le_trans #[← mkAppM ``le_of_eq #[hl], h])
      replaceMainGoal [newGoal.mvarId!]
      evalTactic (← `(tactic| try ac_cancel))
      evalTactic (← `(tactic| try residuate))
      evalTactic (← `(tactic| try (ac_cancel <;> exact le_rfl)))
    | some qs =>
      -- the premise from the chosen factors
      let mut used := Array.replicate others.size false
      let mut chosen : Array Expr := #[]
      for q in qs.getElems do
        let qe ← elabFactorPattern q α
        let some (f, used') ← takeMatch qe others used | do
          if let some (n, body) := Named.namedParts? (← instantiateMVars qe) then
            if body.isMVar then throwError "res_mp: no factor named `{n}`"
          throwError "res_mp: no factor matches{indentExpr qe}"
        used := used'
        chosen := chosen.push f
      if chosen.isEmpty then throwError "res_mp: `using []` chooses no factors"
      let G := fold op' chosen.toList
      let rest := (others.zip used).filterMap fun (f, u) => if u then none else some f
      let premise ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[G, b]) `premise
      let (newGoal, h, eqRhs) ← match rest.toList with
        | [] => do
          let ng ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[c, rhs])
          let h ← mkAppOptM ``Residuated.res_mp_split₀
            #[α, none, res, op, none, none, none, b, c, G, rhs, premise, ng]
          pure (ng, h, (mkApp2 op w G).headBeta)
        | rs => do
          let F := fold op' rs
          let ng ← mkFreshExprSyntheticOpaqueMVar
            (← mkAppM ``LE.le #[(mkApp2 op c F).headBeta, rhs])
          let h ← mkAppOptM ``Residuated.res_mp_split
            #[α, none, res, op, none, none, none, none, b, c, G, F, rhs, premise, ng]
          pure (ng, h, (mkApp2 op w (mkApp2 op G F).headBeta).headBeta)
      let hl ← proveAC (← mkEq lhs eqRhs)
      g.assign (← mkAppM ``le_trans #[← mkAppM ``le_of_eq #[hl], h])
      -- close the premise by cancellation if it can be
      let goals ← getGoals
      setGoals [premise.mvarId!]
      evalTactic (← `(tactic| try (first | exact le_rfl | (ac_cancel <;> exact le_rfl))))
      let left ← getUnsolvedGoals
      setGoals (left ++ newGoal.mvarId! :: goals.drop 1)

end Wand

end SepAlg
