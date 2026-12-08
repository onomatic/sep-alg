import SepAlg.Quantale
import Mathlib.Algebra.Group.Pointwise.Set.Lattice
import Mathlib.Computability.Language

/-!
# Basic quantale instances

From AFP `Quantale_Models.thy` and the product construction in `Quantales.thy`:

* `Set α` over a semigroup, with the pointwise (complex) product: the powerset quantale.
  Over a monoid this is automatically unital, since Mathlib provides `Monoid (Set α)`.
  Both require `open Pointwise`.
* Binary products `α × β` and pi types `∀ i, π i`, componentwise.
* `Language α` with concatenation (AFP `lan_quantale`).
* `Prop` with `* = ∧` and `1 = True` (AFP's `bool` instance), the value quantale for
  assertions. Mathlib has no `Mul Prop`, so the monoid structure is a scoped instance:
  it is only active after `open SepAlg`.
-/

namespace SepAlg

open scoped Pointwise

/-! ### Powerset quantale -/

/-- AFP `instance set :: (semigroup_mult) quantale`. -/
instance Set.isQuantale {α : Type*} [Semigroup α] : IsQuantale (Set α) where
  mul_sSup_distrib x s := by rw [Set.sSup_eq_sUnion, Set.mul_sUnion]; rfl
  sSup_mul_distrib s y := by rw [Set.sSup_eq_sUnion, Set.sUnion_mul]; rfl

/-! ### Products -/

section Prod

variable {α β : Type*} [Mul α] [Mul β] [CompleteLattice α] [CompleteLattice β]

instance Prod.isProtoNearQuantale [IsProtoNearQuantale α] [IsProtoNearQuantale β] :
    IsProtoNearQuantale (α × β) where
  sSup_distr s y := by
    ext <;> simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_sSup, Prod.snd_sSup,
      Prod.fst_iSup, Prod.snd_iSup, sSup_distr, iSup_image]

instance Prod.isProtoQuantale [IsProtoQuantale α] [IsProtoQuantale β] :
    IsProtoQuantale (α × β) where
  sSup_distl x s := by
    ext <;> simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_sSup, Prod.snd_sSup,
      Prod.fst_iSup, Prod.snd_iSup, sSup_distl, iSup_image]

end Prod

instance Prod.isQuantale {α β : Type*} [Semigroup α] [Semigroup β] [CompleteLattice α]
    [CompleteLattice β] [IsQuantale α] [IsQuantale β] : IsQuantale (α × β) :=
  IsProtoQuantale.toIsQuantale

/-! ### Pi types -/

section Pi

variable {ι : Type*} {π : ι → Type*} [∀ i, Mul (π i)] [∀ i, CompleteLattice (π i)]

instance Pi.isProtoNearQuantale [∀ i, IsProtoNearQuantale (π i)] :
    IsProtoNearQuantale (∀ i, π i) where
  sSup_distr s y := by
    ext i
    simp [sSup_apply, iSup_apply, iSup_distr, iSup_subtype']

instance Pi.isProtoQuantale [∀ i, IsProtoQuantale (π i)] : IsProtoQuantale (∀ i, π i) where
  sSup_distl x s := by
    ext i
    simp [sSup_apply, iSup_apply, iSup_distl, iSup_subtype']

end Pi

instance Pi.isQuantale {ι : Type*} {π : ι → Type*} [∀ i, Semigroup (π i)]
    [∀ i, CompleteLattice (π i)] [∀ i, IsQuantale (π i)] : IsQuantale (∀ i, π i) :=
  IsProtoQuantale.toIsQuantale

/-! ### Languages -/

/-- AFP `lan_quantale`. -/
instance Language.isQuantale {α : Type*} : IsQuantale (Language α) where
  mul_sSup_distrib x s := by
    have h : ∀ b : List α, b ∈ sSup s ↔ ∃ t ∈ s, b ∈ t := fun _ => Set.mem_sUnion
    ext w
    simp only [Language.mem_mul, h, Language.mem_iSup]
    aesop
  sSup_mul_distrib s y := by
    have h : ∀ b : List α, b ∈ sSup s ↔ ∃ t ∈ s, b ∈ t := fun _ => Set.mem_sUnion
    ext w
    simp only [Language.mem_mul, h, Language.mem_iSup]
    aesop

/-! ### Truth values -/

/-- `Prop` as a commutative monoid under conjunction. Scoped, since Mathlib gives `Prop`
no multiplication. -/
scoped instance instCommMonoidProp : CommMonoid Prop where
  mul := And
  one := True
  mul_assoc _ _ _ := propext and_assoc
  one_mul _ := true_and _
  mul_one _ := and_true _
  mul_comm _ _ := propext and_comm

@[simp] theorem prop_mul_def (p q : Prop) : p * q = (p ∧ q) := rfl

@[simp] theorem prop_one_def : (1 : Prop) = True := rfl

/-- AFP `bool_ab_unital_quantale` (for `Prop`): conjunction distributes over existentials. -/
instance isQuantaleProp : IsQuantale Prop where
  mul_sSup_distrib p s := by
    apply propext
    simp only [prop_mul_def, sSup_Prop_eq, iSup_Prop_eq]
    aesop
  sSup_mul_distrib s q := by
    apply propext
    simp only [prop_mul_def, sSup_Prop_eq, iSup_Prop_eq]
    aesop

/-- AFP `bool_sep_eq_conj`: in `Prop`, the quantale product is conjunction. -/
theorem prop_sep_eq_conj (p q : Prop) : p * q = (p ∧ q) := rfl

/-- AFP `bool_impl_eq`: in `Prop`, the residual is implication. -/
theorem prop_bres_eq_imp (p q : Prop) : p ⊸ q = (p → q) := by
  apply propext
  simp only [bres, sSup_Prop_eq, prop_mul_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨r, hr, h⟩ hp => hr ⟨hp, h⟩, fun h => ⟨p → q, fun ⟨hp, hpq⟩ => hpq hp, h⟩⟩

end SepAlg
