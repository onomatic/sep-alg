import SepAlg.Quantale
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
-/

namespace SepAlg

/-- `res` is the residual of `op`: `a ≤ res b c ↔ op b a ≤ c`. -/
class Residuated {α : Type*} [Preorder α] (res : α → α → α) (op : outParam (α → α → α)) :
    Prop where
  le_res_iff {a b c : α} : a ≤ res b c ↔ op b a ≤ c

theorem Residuated.le_res_of {α : Type*} [Preorder α] {res op : α → α → α} [Residuated res op]
    {a b c : α} (h : op b a ≤ c) : a ≤ res b c :=
  Residuated.le_res_iff.mpr h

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

end Wand

end SepAlg
