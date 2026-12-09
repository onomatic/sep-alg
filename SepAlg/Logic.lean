import SepAlg.Properties

/-!
# A generic separation logic

This file assembles a separation logic from two generic ingredients, with no per-application
resource algebra to design or verify.

1. **Assertions form a quantale for any partial monoid of resources.** For any commutative
   partial monoid `ρ`, `Assertion ρ = ConvolutionAlgebra ρ Prop` is a commutative unital
   quantale (`SepAlg.Convolution`). Every connective of separation logic is a quantale
   operation, and its laws are quantale lemmas:

   | separation logic        | quantale                 |
   |-------------------------|--------------------------|
   | `P ⊢ Q`                 | `P ≤ Q`                  |
   | `emp`                   | `1`                      |
   | `P ∗ Q`                 | `P * Q`                  |
   | `P -∗ Q`                | `P ⊸ Q` (residual)       |
   | `∃ i, P i`              | `⨆ i, P i`               |
   | `P ∨ Q`, `P ∧ Q`        | `P ⊔ Q`, `P ⊓ Q`         |
   | `⌜φ⌝`                   | `φ` restricted to units  |

2. **Every state type has a canonical partial monoid of resources.** For any type `α`,
   `closedResource α` (`SepAlg.ClosedResource`) is a commutative partial monoid. A resource
   is a point `f : α → α` describing the current state, together with a commutant-closed
   footprint of functions containing it. Footprints are not chosen by hand: they come from
   commutation, and from lenses (`SepAlg.LensLogic`).

On top of these, Hoare triples for programs `c : α → α` are defined once for every `α`, and
the frame rule, sequencing, consequence and existential rules are proved once
(`Triple.frame`, `Triple.seq`, ...). `Triple.sound` connects triples to actual program runs
through the state embedding of `SepAlg.Embedding`.

## Comparison with Iris

Iris builds separation logics from user-supplied resource algebras (cameras), inside one
step-indexed logic of its own, worked in through its proof mode. Here the resource algebra is
derived from the state type itself, and the logic from the resource algebra by convolution, into
any quantale of truth values (`Prop` for `Assertion`). The result is an assertion language on its
own: entailment is the order of a complete lattice, so proofs are ordinary Lean, and through
`SepAlg.Embedding` the assertions serve any logic whose pre- and postconditions are sets of
states, the triples below among them. What Iris does inside its assertions, a program logic does
here (`rg-algebra`, `sep-rg`: interference by rely and guarantee, recursion by fixpoints of
commands, auxiliary state by data refinement). There is no step-indexing, so an invariant that a
specification must define in terms of itself is out of reach. Programs in this file are total
functions. The comparison is set out in `Iris.md` of the `sep-rg-showcase` repository.

## Main definitions

* `emp`, `pureA` (`⌜φ⌝`), wand notation `P -∗ Q`, and the separation logic lemmas in
  `section Connectives`, all derived from the quantale structure.
* `closedResource.allows r c` : program `c` stays within `r`'s footprint.
* `closedResource.act c r` : the resource after running `c`.
* `Triple P c Q` : from any resource satisfying `P`, `c` stays within its footprint and
  produces a resource satisfying `Q`.
* `Triple.wand`, `Triple.apply` : the wand form of a triple, and how to use it in any context
  by proving an entailment rather than choosing a frame.
* `wp c Q` : the weakest precondition, with `Triple P c Q ↔ P ≤ wp c Q`.
-/

namespace SepAlg

/-! ### Connectives -/

section Connectives

-- All connective lemmas share one set of hypotheses on `ρ`, for uniform use downstream.
set_option linter.unusedSectionVars false

variable {ρ : Type} [partial_semigroup ρ] [partial_monoid ρ]
  [commutative_partial_semigroup ρ]

/-- The empty assertion: holds exactly of units. -/
def emp : Assertion ρ := 1

/-- A pure assertion `⌜φ⌝`: `φ` holds and the resource is empty. -/
def pureA (φ : Prop) : Assertion ρ :=
  ConvolutionAlgebra.ofFun fun r => φ ∧ r ∈ partial_monoid.E

@[inherit_doc] notation "⌜" φ "⌝" => pureA φ

/-- The magic wand is the residual of separating conjunction. -/
infixr:25 " -∗ " => bres

theorem emp_apply (r : ρ) : (emp : Assertion ρ) r ↔ r ∈ partial_monoid.E := by
  change (⨆ (_ : r ∈ partial_monoid.E), (1 : Prop)) ↔ _
  simp [iSup_Prop_eq]

theorem pureA_apply (φ : Prop) (r : ρ) :
    (⌜φ⌝ : Assertion ρ) r ↔ φ ∧ r ∈ partial_monoid.E :=
  Iff.rfl

variable {P P' Q Q' R : Assertion ρ}

theorem sep_comm (P Q : Assertion ρ) : P * Q = Q * P := mul_comm P Q

theorem sep_assoc (P Q R : Assertion ρ) : P * Q * R = P * (Q * R) := mul_assoc P Q R

@[simp] theorem emp_sep (P : Assertion ρ) : emp * P = P := one_mul P

@[simp] theorem sep_emp (P : Assertion ρ) : P * emp = P := mul_one P

/-- `emp` is the unit of `∗`: what `ac_cancel` leaves on a side whose factors all cancel. -/
instance (priority := high) : Std.LawfulIdentity (α := Assertion ρ) (· * ·) emp where
  left_id := emp_sep
  right_id := sep_emp

@[gcongr] theorem sep_mono (h₁ : P ≤ P') (h₂ : Q ≤ Q') : P * Q ≤ P' * Q' :=
  (mult_isor h₁).trans (mult_isol h₂)

@[gcongr] theorem sep_mono_left (h : P ≤ P') : P * Q ≤ P' * Q := mult_isor h

@[gcongr] theorem sep_mono_right (h : Q ≤ Q') : P * Q ≤ P * Q' := mult_isol h

/-- Wand introduction and elimination, as one adjunction. -/
theorem wand_iff : P * Q ≤ R ↔ Q ≤ (P -∗ R) := bres_galois

theorem le_wand_iff : Q ≤ (P -∗ R) ↔ P * Q ≤ R := wand_iff.symm

theorem wand_intro (h : P * Q ≤ R) : Q ≤ (P -∗ R) := wand_iff.mp h

theorem wand_elim : P * (P -∗ Q) ≤ Q := bres_canc1

/-- The canonical frame step: any frame `F` lies under `Q -∗ Q * F`. -/
theorem le_wand_sep (Q F : Assertion ρ) : F ≤ (Q -∗ Q * F) := wand_intro le_rfl

theorem emp_le_wand_self (Q : Assertion ρ) : emp ≤ (Q -∗ Q) := bres_one

theorem sep_exists {ι : Sort*} (P : Assertion ρ) (Q : ι → Assertion ρ) :
    P * (⨆ i, Q i) = ⨆ i, P * Q i := iSup_distl P Q

theorem exists_sep {ι : Sort*} (P : ι → Assertion ρ) (Q : Assertion ρ) :
    (⨆ i, P i) * Q = ⨆ i, P i * Q := iSup_distr P Q

theorem sep_or (P Q R : Assertion ρ) : P * (Q ⊔ R) = P * Q ⊔ P * R := sup_distl

theorem pureA_le_emp (φ : Prop) : (⌜φ⌝ : Assertion ρ) ≤ emp := fun r h =>
  (emp_apply r).mpr h.2

theorem pureA_true : (⌜True⌝ : Assertion ρ) = emp := by
  ext r
  rw [pureA_apply, emp_apply, true_and]

theorem pureA_sep_le (φ : Prop) (P : Assertion ρ) : ⌜φ⌝ * P ≤ P :=
  (sep_mono_left (pureA_le_emp φ)).trans (emp_sep P).le

theorem pureA_sep_of {φ : Prop} (h : φ) (P : Assertion ρ) : ⌜φ⌝ * P = P := by
  rw [show (⌜φ⌝ : Assertion ρ) = ⌜True⌝ by rw [eq_true h], pureA_true, emp_sep]

theorem or_sep (P Q R : Assertion ρ) : (P ⊔ Q) * R = P * R ⊔ Q * R := sup_distr

/-- A pure assertion is an existential over proofs of `φ`, of `emp`. So it moves out of a
separating conjunction as any existential does, and `φ` into the Lean context (`sep_pull`). -/
theorem pureA_eq_iSup (φ : Prop) : (⌜φ⌝ : Assertion ρ) = ⨆ (_ : φ), emp := by
  ext r
  simp only [pureA_apply, ConvolutionAlgebra.iSup_apply, iSup_Prop_eq, emp_apply, exists_prop]

end Connectives

/-- Rearranges separating conjunctions up to associativity and commutativity. -/
macro "sep_ac" : tactic => `(tactic| ac_rfl)

/-! ### Programs and triples over `closedResource α` -/

namespace closedResource

variable {α : Type}

/-- Program `c` stays within the footprint of `r`. -/
def allows (r : closedResource α) (c : α → α) : Prop := c ∈ r.basis.carrier

/-- The resource after running `c` inside `r`'s footprint. -/
def act (c : α → α) (r : closedResource α) (h : r.allows c) : closedResource α :=
  ⟨(c ∘ r.point, r.basis),
    comp_mem r.basis (f := c) (g := r.point) h r.point_mem_basis⟩

@[simp] theorem point_act (c : α → α) (r : closedResource α) (h : r.allows c) :
    (r.act c h).point = c ∘ r.point := rfl

@[simp] theorem basis_act (c : α → α) (r : closedResource α) (h : r.allows c) :
    (r.act c h).basis = r.basis := rfl

theorem allows_id (r : closedResource α) : r.allows id := id_mem _

theorem allows_comp {r : closedResource α} {c d : α → α} (hc : r.allows c) (hd : r.allows d) :
    r.allows (d ∘ c) := comp_mem _ hd hc

theorem act_id (r : closedResource α) : r.act id r.allows_id = r := ext rfl rfl

theorem act_comp {r : closedResource α} {c d : α → α} (hc : r.allows c) (hd : r.allows d) :
    r.act (d ∘ c) (allows_comp hc hd) = (r.act c hc).act d hd := ext rfl rfl

/-- A program allowed by a part is allowed by the whole. -/
theorem allows_mul_left {r s : closedResource α} {c : α → α} (h : r.allows c) :
    (partial_semigroup.mul r s).allows c :=
  ClosedSet.left_subset_mul r.basis s.basis h

/-- Running inside the left part of a merge only changes that part. -/
theorem act_mul {r s : closedResource α} {c : α → α} (h : r.allows c) :
    (partial_semigroup.mul r s).act c (allows_mul_left h) =
      partial_semigroup.mul (r.act c h) s :=
  ext rfl rfl

theorem D_act {r s : closedResource α} {c : α → α} (h : r.allows c) :
    r.act c h ## s ↔ r ## s := Iff.rfl

end closedResource

open closedResource

variable {α : Type}

/-- The Hoare triple `{P} c {Q}`: from any resource satisfying `P`, the program `c` stays within
its footprint, and the resulting resource satisfies `Q`. -/
def Triple (P : Assertion (closedResource α)) (c : α → α) (Q : Assertion (closedResource α)) :
    Prop :=
  ∀ r, P r → ∃ h : r.allows c, Q (r.act c h)

namespace Triple

variable {P P' Q Q' R F : Assertion (closedResource α)} {c d : α → α}

/-- The rule of consequence. -/
theorem conseq (hP : P' ≤ P) (hQ : Q ≤ Q') (h : Triple P c Q) : Triple P' c Q' := fun r hr =>
  let ⟨hc, hq⟩ := h r (hP r hr)
  ⟨hc, hQ _ hq⟩

/-- The skip rule. -/
theorem skip : Triple P id P := fun r hr => ⟨r.allows_id, by rwa [act_id]⟩

/-- The sequencing rule. -/
theorem seq (h₁ : Triple P c Q) (h₂ : Triple Q d R) : Triple P (d ∘ c) R := fun r hr =>
  let ⟨hc, hq⟩ := h₁ r hr
  let ⟨hd, hr'⟩ := h₂ _ hq
  ⟨allows_comp hc hd, by rwa [act_comp hc hd]⟩

/-- The frame rule. -/
theorem frame (h : Triple P c Q) : Triple (P * F) c (Q * F) := by
  intro t ht
  obtain ⟨r, s, hrs, rfl, hP, hF⟩ := (Assertion.mul_apply P F t).mp ht
  obtain ⟨hc, hQ⟩ := h r hP
  refine ⟨allows_mul_left hc, ?_⟩
  rw [act_mul hc]
  exact (Assertion.mul_apply Q F _).mpr ⟨r.act c hc, s, (D_act hc).mpr hrs, rfl, hQ, hF⟩

/-- The frame rule, framing on the left. -/
theorem frame_left (h : Triple P c Q) : Triple (F * P) c (F * Q) := by
  rw [sep_comm F P, sep_comm F Q]
  exact h.frame

/-- The existential rule. -/
theorem exists_pre {ι : Sort*} {P : ι → Assertion (closedResource α)}
    (h : ∀ i, Triple (P i) c Q) : Triple (⨆ i, P i) c Q := by
  intro r hr
  rw [ConvolutionAlgebra.iSup_apply, iSup_Prop_eq] at hr
  obtain ⟨i, hi⟩ := hr
  exact h i r hi

/-- The disjunction rule. -/
theorem or_pre (h₁ : Triple P c Q) (h₂ : Triple P' c Q) : Triple (P ⊔ P') c Q := by
  intro r hr
  rcases hr with hr | hr
  · exact h₁ r hr
  · exact h₂ r hr

/-! #### The wand form

Every triple `{P} c {Q}` has an equivalent form with an arbitrary postcondition,
`{P ∗ (Q -∗ R)} c {R}` (`Triple.wand`, `Triple.iff_wand`). To use a triple in a larger
context `S`, there is then no frame to choose: it is enough to prove the entailment
`S ⊢ P ∗ (Q -∗ R)` (`Triple.apply`). That entailment is discharged by the wand adjunction
(`wand_iff`), cancelling common factors (`sep_mono_right`), and rearranging (`sep_ac`). The
frame rule itself is the special case `S = P ∗ F`, via `le_wand_sep` (`Triple.frame_of_wand`). -/

/-- The wand form of a triple: the postcondition is arbitrary. -/
theorem wand (h : Triple P c Q) (R : Assertion (closedResource α)) :
    Triple (P * (Q -∗ R)) c R :=
  conseq le_rfl wand_elim h.frame

theorem iff_wand : Triple P c Q ↔ ∀ R, Triple (P * (Q -∗ R)) c R :=
  ⟨wand, fun h => conseq ((sep_emp P).ge.trans (sep_mono_right (emp_le_wand_self Q))) le_rfl
    (h Q)⟩

/-- Using a triple in a context `S`: no frame needs choosing, only an entailment. -/
theorem apply (h : Triple P c Q) {S R : Assertion (closedResource α)}
    (hS : S ≤ P * (Q -∗ R)) : Triple S c R :=
  conseq hS le_rfl (h.wand R)

/-- The frame rule recovered from the wand form. -/
theorem frame_of_wand (h : Triple P c Q) : Triple (P * F) c (Q * F) :=
  h.apply (sep_mono_right (le_wand_sep Q F))

open PointedResource in
/-- Soundness: if a state is described by the precondition, running the program gives a state
described by the postcondition. -/
theorem sound (h : Triple P c Q) {s : α} (hs : s ∈ embed P) : c s ∈ embed Q := by
  obtain ⟨r, hr, b, rfl⟩ := hs
  obtain ⟨hc, hq⟩ := h r hr
  exact ⟨r.act c hc, hq, b, rfl⟩

end Triple

/-! ### Weakest preconditions -/

section WP

variable {P Q R : Assertion (closedResource α)} {c : α → α}

/-- The weakest precondition: the join of all preconditions. -/
def wp (c : α → α) (Q : Assertion (closedResource α)) : Assertion (closedResource α) :=
  sSup {P | Triple P c Q}

theorem triple_wp : Triple (wp c Q) c Q := by
  intro r hr
  rw [wp, ConvolutionAlgebra.sSup_apply] at hr
  simp only [iSup_Prop_eq] at hr
  obtain ⟨P, hP, hr⟩ := hr
  exact hP r hr

/-- Triples are exactly entailments into the weakest precondition. -/
theorem triple_iff_le_wp : Triple P c Q ↔ P ≤ wp c Q :=
  ⟨fun h => le_sSup h, fun h => Triple.conseq h le_rfl triple_wp⟩

@[gcongr] theorem wp_mono (h : Q ≤ R) : wp c Q ≤ wp c R :=
  triple_iff_le_wp.mp (Triple.conseq le_rfl h triple_wp)

/-- The wand form, stated with weakest preconditions. -/
theorem Triple.le_wp_wand (h : Triple P c Q) (R : Assertion (closedResource α)) :
    P * (Q -∗ R) ≤ wp c R :=
  triple_iff_le_wp.mp (h.wand R)

theorem wp_seq (c d : α → α) (R : Assertion (closedResource α)) :
    wp c (wp d R) ≤ wp (d ∘ c) R :=
  triple_iff_le_wp.mp (triple_wp.seq triple_wp)

end WP

end SepAlg
