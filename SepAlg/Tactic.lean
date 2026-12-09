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

Two more move resources between the entailment and Lean, as Iris's proof mode does with its
context:

* **pulling out** (`sep_pull`): existentials, disjunctions and pure facts on the left become
  Lean binders, hypotheses and cases (Iris's `iDestruct` with `%`, `[ | ]` and `[x H]`);
* **using a wand** (`sep_mp`): a wand on the left consumes its premise from the other
  resources and gives its conclusion (Iris's `iApply` on a wand hypothesis, with the premise
  framed from the context). This is the generic `res_mp` (`SepAlg.Wand`), modus ponens for any
  residual of an associative, commutative, monotone operator.

Factors can be named, `x ∷ A` (`SepAlg.Named`), which changes nothing proved: `sep_name a b h`
names the resources on the left, and the tactics above refer to them by name, as in
`sep_mp h using [a, b] as q`. The left-hand side of `≤` is then the context, with names, and no
separate proof mode is needed.

All four are lattice steps: monotonicity of `∗`, the residuation adjunction, and the
distribution of `∗` over joins (`iSup_distl`, `iSup_distr`), which is what a quantale is.

`sep_solve` alternates cancellation and wands until the goal closes by reflexivity. Together with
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

/-- `sep_pull` moves existentials, disjunctions and pure facts out of the left-hand side of an
entailment and into Lean: `(⨆ x, P x) * ⌜φ⌝ * R ≤ S` becomes `∀ x, φ → P x * R ≤ S`, and a
disjunction among the factors gives one goal per disjunct. `sep_pull x h` introduces the
names given, as `intro x h`. Only the left-hand side is rewritten. -/
syntax (name := sepPull) "sep_pull" (ppSpace colGt term:max)* : tactic

macro_rules
  | `(tactic| sep_pull $xs*) => do
    let intros ← if xs.isEmpty then `(tactic| skip) else `(tactic| intro $xs*)
    `(tactic| (
      conv_lhs =>
        try simp only [pureA_eq_iSup, iSup_distr, iSup_distl, sup_distr, sup_distl, emp_sep,
          sep_emp, mult_botl, mult_botr]
      simp only [iSup_le_iff, sup_le_iff, bot_le, implies_true, and_true, true_and]
      $intros:tactic
      try (repeat' apply And.intro)))

/-- `res_mp` for the magic wand: a wand `P -∗ Q` among the resources on the left is used, `P`
cancelled against the rest and `Q` joining it. So `P * (P -∗ Q) * F ≤ R` becomes `Q * F ≤ R`.
`sep_mp h` uses the wand named `h` (or matching a pattern), `sep_mp h using [y, z]` takes its
premise from the factors `y` and `z` only, and `sep_mp … as q` names its conclusion `q`. -/
syntax (name := sepMp) "sep_mp" Wand.resMpArgs : tactic

macro_rules
  | `(tactic| sep_mp $a:resMpArgs) =>
    `(tactic| (res_mp $a:resMpArgs; all_goals try simp only [sep_emp, emp_sep]))

/-- `name_factors` for assertions: `sep_name x y z` names the resources on the left, so that
`sep_mp`, `sep_cancel` and `grw_in` can refer to them: `x ∷ A * y ∷ B * z ∷ C ≤ R`. -/
syntax (name := sepName) "sep_name" (ppSpace colGt Lean.binderIdent)+ : tactic

macro_rules
  | `(tactic| sep_name $xs*) => `(tactic| name_factors $xs*)

/-- `sep_auto` searches for a proof of an entailment, by `aesop` with only the rules here: the
pure, existential and disjunctive facts on the left are pulled out (`sep_pull`), conjunctions,
universals and wands on the right are introduced, wands on the left are used (`sep_mp`),
common factors are cancelled (`ac_cancel`), and existentials and disjunctions on the right are
chosen, their witnesses by unification. It closes the goal or fails, leaving it unchanged.

Every rule is a lattice or quantale law: `le_inf_iff`, `le_iInf_iff`, `iSup_le_iff`,
`sup_le_iff`, `le_iSup_of_le`, `le_sup_of_le_left`, the distribution of `∗` over joins, the
monotonicity of `∗`, and the residuations `le_wand_iff` and `le_himp_iff`. So it works in any
lattice whose operators the tactics know (`MonoOp`, `Residuated`), such as the commands of a
rely-guarantee algebra under `∥`, `⋒` and `⊓`, except that joins on the left are distributed
only over `∗`. -/
macro "sep_auto" : tactic => `(tactic|
  aesop (config := { useDefaultSimpSet := false, terminal := true }) (rule_sets := [-default])
    (add norm simp [pureA_eq_iSup, iSup_distr, iSup_distl, sup_distr, sup_distl, emp_sep,
      sep_emp, mult_botl, mult_botr, iSup_le_iff, sup_le_iff, le_inf_iff, le_iInf_iff, bot_le,
      le_top, le_wand_iff, le_himp_iff])
    (add unsafe 90% (by sep_mp))
    (add unsafe 80% (by ac_cancel))
    (add unsafe 70% apply le_iSup_of_le)
    (add unsafe 50% apply le_sup_of_le_left)
    (add unsafe 50% apply le_sup_of_le_right)
    (add safe (by exact le_rfl)))

end SepAlg.Tactic
