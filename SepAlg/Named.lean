import Mathlib.Order.Basic
import Mathlib.Tactic.GCongr

/-!
# Named terms

`x ∷ a` is `a` with the name `x` attached: `named "x" a`, which unfolds to `a`. A name changes
nothing that is proved, so a proof may name the factors of an entailment and refer to them by
name, without a separate proof mode and its own context: the left-hand side of `≤` is the
context, and the names are written into it.

Names are seen only where a tactic looks for them. Everywhere else `named` is reducible and so
transparent: cancellation, rearrangement and rewriting see the named term, and a rewrite of a
named term drops its name, as a hypothesis used up in Iris's proof mode loses its own. A pattern
`x ∷ p` matches only a term named `x`, with `p` matched against the term (`matchNamed`): this is
how `res_mp`, `sep_mp` and the hints of `ac_cancel` find a factor by its name. Names are given
by `name_factors` (`sep_name`), by the `as` of `res_mp`, or written in a statement.

The idea is that of Iris's `named` propositions, `"H" ∷ P`, from Perennial: there they name the
conjuncts inside a definition, to be taken apart by the proof mode. A name on a term is also a
product with a set of names ordered by the total relation, so that the projection is an
equivalence of preorders; the tag is that product with the equivalence holding by definition.
-/

namespace SepAlg

/-- `x ∷ a`: the term `a`, named `x`. -/
@[reducible] def named {α : Sort*} (_n : String) (a : α) : α := a

/-- `x ∷ a`: the term `a`, named `x`. Binds tighter than `*`, so `x ∷ A * y ∷ B` names both
factors. -/
syntax:75 ident " ∷ " term:75 : term

macro_rules
  | `($x:ident ∷ $a) => `(named $(Lean.quote (toString x.getId)) $a)

/-- Show `named "x" a` as `x ∷ a`. -/
@[app_unexpander named] def unexpandNamed : Lean.PrettyPrinter.Unexpander
  | `($_ $n:str $a) => `($(Lean.mkIdent (.mkSimple n.getString)):ident ∷ $a)
  | _ => throw ()

@[gcongr] theorem named_mono {α : Type*} [Preorder α] (n : String) {a b : α} (h : a ≤ b) :
    (named n a) ≤ named n b :=
  h

namespace Named

open Lean Meta

/-- The name and the term of `x ∷ a`. -/
def namedParts? (e : Expr) : Option (String × Expr) :=
  if e.isAppOfArity ``named 3 then
    match e.appFn!.appArg! with
    | .lit (.strVal s) => some (s, e.appArg!)
    | _ => none
  else none

/-- A term without its name. -/
def strip (e : Expr) : Expr :=
  match namedParts? e with
  | some (_, a) => a
  | none => e

/-- Whether `e` matches the pattern `p`, assigning `p`'s holes. A named pattern `x ∷ q` matches
only a term named `x`, by `q`; any other pattern matches as `isDefEq` does, through names. -/
def matchNamed (p e : Expr) : MetaM Bool := do
  let p ← instantiateMVars p
  match namedParts? p with
  | some (n, q) =>
    match namedParts? e with
    | some (m, a) => if n == m then isDefEq q a else return false
    | none => return false
  | none => isDefEq p e

end Named

end SepAlg
