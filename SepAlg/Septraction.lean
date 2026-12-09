import SepAlg.Tactic

/-!
# Septraction and separating coimplication

The operators for forward reasoning of Bannister, Höfner and Klein, *Backwards and Forwards
with Separation Logic* (ITP 2018). They are defined directly on any convolution algebra
`ConvolutionAlgebra α Q` over a proto-quantale `Q`, with no Boolean structure, by the
same split-and-combine pattern as convolution itself:

* `P -⊛ X`, septraction: `(P -⊛ X) x = ⨆ y, P y * X (y · x)`. It removes `P` from `X`:
  the `x` that some `P`-part `y` extends to an `X`.
* `P ❀∗ R`, separating coimplication: `(P ❀∗ R) z = ⨅ (y · x = z), P y ⊸ R x`. Every split
  of `z` with a `P`-part leaves an `R`.

Compare the wand, `(P -∗ R) x = ⨅ y, P y ⊸ R (y · x)` (`bres_apply`): septraction is to
the wand what convolution is to coimplication — the same index set, a join of products
instead of a meet of residuals.

In a Boolean setting (assertions) they are the de Morgan duals of the wand and separating
conjunction, as in the paper (`Assertion.sept_eq`, `Assertion.coimp_eq`), but nothing here
depends on that.

## Main results

* `sept_le_iff` : `P -⊛ X ≤ R ↔ X ≤ P ❀∗ R`, a Galois connection, in any convolution algebra
  over a proto-quantale.
* `bres_apply` : the wand, pointwise.
* `Assertion.sept_apply`, `Assertion.coimp_apply` : the operators on assertions, as formulas.
* `Assertion.sept_eq`, `Assertion.coimp_eq` : agreement with the Boolean definitions.
* `le_sep_sept` : reverse modus ponens, `X ≤ P ∗ (P -⊛ X)` whenever `X ≤ P ∗ ⊤`.
* `Precise P` : `P ∗ R ≤ P ❀∗ R` for every `R`, and `sept_sep_le` : septraction cancels,
  `P -⊛ (P ∗ R) ≤ R`, for precise `P`.
* `Assertion.precise_iff` : on assertions, precision is the familiar uniqueness of splits.
-/

namespace SepAlg

/-! ### Assertions form a complete Boolean algebra -/

namespace ConvolutionAlgebra

variable {α : Type} {Q : Type*}

instance [CompleteBooleanAlgebra Q] : CompleteBooleanAlgebra (ConvolutionAlgebra α Q) :=
  inferInstanceAs (CompleteBooleanAlgebra (α → Q))

end ConvolutionAlgebra

open ConvolutionAlgebra

/-! ### The operators on convolution algebras -/

section Conv

-- All lemmas share one set of hypotheses, for uniform use downstream.
set_option linter.unusedSectionVars false

variable {α : Type} [partial_semigroup α] {Q : Type*} [Mul Q] [CompleteLattice Q]
  [IsProtoQuantale Q] {P X R : ConvolutionAlgebra α Q}

/-- Septraction: `P -⊛ X` removes `P` from `X`. -/
def sept (P X : ConvolutionAlgebra α Q) : ConvolutionAlgebra α Q :=
  fun x => ⨆ (y : α) (_ : y ## x), P y * X (partial_semigroup.mul y x)

/-- Separating coimplication: every split with a `P` part leaves an `R`. -/
def coimp (P R : ConvolutionAlgebra α Q) : ConvolutionAlgebra α Q :=
  fun z => ⨅ (y : α) (x : α) (_ : y ## x ∧ partial_semigroup.mul y x = z), P y ⊸ R x

@[inherit_doc] infixr:25 " -⊛ " => sept

@[inherit_doc] infixr:25 " ❀∗ " => coimp

theorem sept_apply' (P X : ConvolutionAlgebra α Q) (x : α) :
    (P -⊛ X) x = ⨆ (y : α) (_ : y ## x), P y * X (partial_semigroup.mul y x) := rfl

theorem coimp_apply' (P R : ConvolutionAlgebra α Q) (z : α) :
    (P ❀∗ R) z = ⨅ (y : α) (x : α) (_ : y ## x ∧ partial_semigroup.mul y x = z), P y ⊸ R x :=
  rfl

/-- Both sides say: `P y * X (y · x) ≤ R x` for every defined `y · x`. -/
theorem sept_le_iff : (P -⊛ X) ≤ R ↔ X ≤ (P ❀∗ R) := by
  simp only [le_def, sept_apply', coimp_apply', iSup₂_le_iff, le_iInf_iff, ← bres_galois]
  constructor
  · rintro h _ y x ⟨hyx, rfl⟩
    exact h x y hyx
  · intro h x y hyx
    exact h _ y x ⟨hyx, rfl⟩

/-- Coimplication is the residual of septraction. -/
instance Residuated.coimp : Residuated (α := ConvolutionAlgebra α Q) coimp sept :=
  ⟨sept_le_iff.symm⟩

@[gcongr] theorem sept_mono_right (h : X ≤ R) : (P -⊛ X) ≤ (P -⊛ R) := fun _ =>
  iSup₂_mono fun _ _ => mult_isol (h _)

@[gcongr]
theorem sept_mono_left {P P' : ConvolutionAlgebra α Q} (h : P ≤ P') : (P -⊛ X) ≤ (P' -⊛ X) :=
  fun _ => iSup₂_mono fun _ _ => mult_isor (h _)

/-- The wand, pointwise: the meet over every extension `y` of `x` by a `P`-part. -/
theorem bres_apply (P R : ConvolutionAlgebra α Q) (x : α) :
    (P ⊸ R) x = ⨅ (y : α) (_ : y ## x), P y ⊸ R (partial_semigroup.mul y x) := by
  refine le_antisymm (le_iInf₂ fun y hyx => bres_galois.mp ?_) ?_
  · refine le_trans ?_ ((bres_canc1 (x := P) (y := R)) _)
    rw [mul_apply]
    exact le_iSup₂_of_le y x (le_iSup_of_le ⟨hyx, rfl⟩ le_rfl)
  · let W : ConvolutionAlgebra α Q :=
      fun x => ⨅ (y : α) (_ : y ## x), P y ⊸ R (partial_semigroup.mul y x)
    change W x ≤ _
    refine (bres_galois.mp (show P * W ≤ R from fun z => ?_) : W ≤ P ⊸ R) x
    rw [mul_apply]
    refine iSup₂_le fun y x => iSup_le fun ⟨hyx, he⟩ => ?_
    subst he
    exact (mult_isol (iInf₂_le y hyx)).trans bres_canc1

end Conv

/-! ### Assertions -/

namespace Assertion

variable {ρ : Type} [partial_semigroup ρ] {P X R : Assertion ρ}

theorem sept_apply (P X : Assertion ρ) (x : ρ) :
    (P -⊛ X) x ↔ ∃ y, y ## x ∧ P y ∧ X (partial_semigroup.mul y x) := by
  simp only [sept_apply', iSup_Prop_eq, prop_mul_def, exists_prop]

theorem coimp_apply (P R : Assertion ρ) (z : ρ) :
    (P ❀∗ R) z ↔ ∀ y x, y ## x → partial_semigroup.mul y x = z → P y → R x := by
  simp only [coimp_apply', iInf_Prop_eq, prop_bres_eq_imp, and_imp]

theorem wand_apply (P R : Assertion ρ) (x : ρ) :
    (P ⊸ R) x ↔ ∀ y, y ## x → P y → R (partial_semigroup.mul y x) := by
  simp only [bres_apply, iInf_Prop_eq, prop_bres_eq_imp]

/-- Septraction is the dual of the wand. -/
theorem sept_eq (P X : Assertion ρ) : (P -⊛ X) = (P ⊸ Xᶜ)ᶜ := by
  ext x
  change _ ↔ ¬ (P ⊸ Xᶜ) x
  rw [sept_apply, wand_apply]
  exact ⟨fun ⟨y, hyx, hy, hx⟩ h => h y hyx hy hx,
    fun h => by_contra fun h' => h fun y hyx hy hx => h' ⟨y, hyx, hy, hx⟩⟩

/-- Coimplication is the dual of separating conjunction. -/
theorem coimp_eq (P R : Assertion ρ) : (P ❀∗ R) = (P * Rᶜ)ᶜ := by
  ext z
  change _ ↔ ¬ (P * Rᶜ) z
  rw [coimp_apply, Assertion.mul_apply]
  constructor
  · rintro h ⟨y, x, hyx, he, hy, hx⟩
    exact hx (h y x hyx he hy)
  · intro h y x hyx he hy
    by_contra hx
    exact h ⟨y, x, hyx, he, hy, hx⟩

/-- Reverse modus ponens: an `X` containing a `P` splits as that `P` and the rest of `X`.
The witness is the split itself; no precision is needed. -/
theorem le_sep_sept (h : X ≤ P * ⊤) : X ≤ P * (P -⊛ X) := by
  intro z hz
  obtain ⟨y, x, hyx, rfl, hy, -⟩ := (Assertion.mul_apply _ _ _).mp (h z hz)
  exact (Assertion.mul_apply _ _ _).mpr ⟨y, x, hyx, rfl, hy, (sept_apply _ _ _).mpr ⟨y, hyx, hy, hz⟩⟩

end Assertion

export Assertion (le_sep_sept)

/-! ### Precision -/

section Precise

set_option linter.unusedSectionVars false

variable {α : Type} [partial_semigroup α] {Q : Type*} [Mul Q] [CompleteLattice Q]
  [IsProtoQuantale Q] {P R : ConvolutionAlgebra α Q}

/-- Precision, as in the paper: every split of `P ∗ R` with a `P` part leaves an `R`. -/
class Precise (P : ConvolutionAlgebra α Q) : Prop where
  sep_le_coimp (R : ConvolutionAlgebra α Q) : P * R ≤ (P ❀∗ R)

/-- Septraction cancels against a precise assertion. -/
theorem sept_sep_le [Precise P] : (P -⊛ P * R) ≤ R :=
  sept_le_iff.mpr (Precise.sep_le_coimp R)

/-- Precision is exactly cancellation. -/
theorem precise_iff_sept_sep_le : Precise P ↔ ∀ R, (P -⊛ P * R) ≤ R :=
  ⟨fun _ _ => sept_sep_le, fun h => ⟨fun R => sept_le_iff.mp (h R)⟩⟩

end Precise

namespace Assertion

variable {ρ : Type} [partial_semigroup ρ] {P : Assertion ρ}

/-- On assertions, precision is the familiar condition: two splits of the same resource
with `P`-parts have the same remainder. (With a cancellative `·` this says the `P`-parts
coincide too.) The forward direction takes `R` to be the singleton of one remainder. -/
theorem precise_iff : Precise P ↔ ∀ y x y' x', y ## x → y' ## x' →
    partial_semigroup.mul y x = partial_semigroup.mul y' x' → P y → P y' → x = x' := by
  constructor
  · intro hP y x y' x' hyx hyx' he hy hy'
    have := hP.sep_le_coimp (ConvolutionAlgebra.ofFun fun r => r = x) _
      ((Assertion.mul_apply _ _ _).mpr ⟨y, x, hyx, rfl, hy, rfl⟩)
    exact ((coimp_apply _ _ _).mp this y' x' hyx' he.symm hy').symm
  · intro h
    refine ⟨fun R z hz => (coimp_apply _ _ _).mpr fun y' x' hyx' he hy' => ?_⟩
    obtain ⟨y, x, hyx, rfl, hy, hx⟩ := (Assertion.mul_apply _ _ _).mp hz
    exact h y x y' x' hyx hyx' he.symm hy hy' ▸ hx

end Assertion

end SepAlg
