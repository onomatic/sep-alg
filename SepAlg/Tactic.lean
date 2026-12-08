import SepAlg.Logic
import SepAlg.Cancel
import SepAlg.Wand

/-!
# Tactics for separation logic entailments

Entailments between assertions are closed by two moves:

* **cancellation** (`sep_cancel`): remove factors common to both sides, up to associativity
  and commutativity, using monotonicity of `∗`. `sep_cancel [e₁, …]` cancels exactly the
  pairs given by the entailments `eᵢ`;
* **the wand adjunction** (`sep_wand`): turn `F ⊢ Q -∗ R` into `Q ∗ F ⊢ R`.

These are the separation logic names for two generic tactics: `ac_cancel` (`SepAlg.Cancel`),
for any monotone associative commutative operator on a preorder, and `residuate`
(`SepAlg.Wand`), for any residual of a binary operator, including Heyting implication.

`sep_solve` alternates the two until the goal closes by reflexivity. Together with
`Triple.apply`, this makes applying a local triple in a larger context automatic: the side
entailment `S ⊢ P ∗ (Q -∗ R)` is exactly of this shape.

The design follows the `sep_cancel` and `sep_solve` tactics of the Isabelle/HOL
separation-algebra library.
-/

namespace SepAlg.Tactic

/-- `ac_cancel` for separating conjunction. -/
syntax (name := sepCancel) "sep_cancel" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| sep_cancel) => `(tactic| ac_cancel)
  | `(tactic| sep_cancel [$hs,*]) => `(tactic| ac_cancel [$hs,*])

/-- `residuate` for the magic wand. -/
macro "sep_wand" : tactic => `(tactic| residuate)

/-- Close a separation logic entailment by cancelling common factors and introducing wands. -/
macro "sep_solve" : tactic =>
  `(tactic| ((repeat (first | exact le_rfl | ac_cancel | residuate)); done))

end SepAlg.Tactic
