import SepAlg.PartialMonoid
import SepAlg.Quantale
import SepAlg.QuantaleInstances
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Convolution algebras

Port of the convolution part of the AFP `Partial Semigroups and Convolution Algebras`
entry: functions from a partial semigroup/monoid into a quantale.

For `f g : α → Q`, the convolution `conv f g` is
`fun x => ⨆ y z, (y ## z ∧ y ++ z = x), f y * g z`.

## Main results

* `ConvolutionAlgebra α Q` : a type synonym for `α → Q` whose multiplication is `conv`,
  rather than Mathlib's pointwise product on functions. The lattice structure is pointwise.
* Distributivity lifts from `Q` to `ConvolutionAlgebra α Q`, for `IsProtoNearQuantale` and
  `IsProtoQuantale`.
* Associativity: over a partial semigroup `α` and a proto-quantale `Q` with associative
  multiplication, `ConvolutionAlgebra α Q` is a semigroup (`conv_assoc`), so a quantale `Q`
  gives a quantale `ConvolutionAlgebra α Q`.
* Units: over a partial monoid, `ConvolutionAlgebra α Q` is a monoid with unit
  `δ x = ⨆ (_ : x ∈ E), 1`.
* Commutativity: over a commutative partial semigroup, convolution is commutative. With a
  unit, a commutative monoid, ordered over a quantale (`IsOrderedMonoid`), so finite
  separating conjunctions are `Finset.prod`, with Mathlib's lemmas for them.
* `Assertion α := ConvolutionAlgebra α Prop`, where the product is separating conjunction
  (`Assertion.mul_apply`).
-/

namespace SepAlg

/-- The convolution algebra: functions from a partial semigroup `α` into `Q`, with
convolution (`conv`) as multiplication. A type synonym for `α → Q`, so that Mathlib's
pointwise product on functions is not used; compare Mathlib's `MonoidAlgebra`. -/
def ConvolutionAlgebra (α : Type) (Q : Type*) : Type _ := α → Q

namespace ConvolutionAlgebra

variable {α : Type} {Q : Type*}

/-- View a function as an element of the convolution algebra. -/
def ofFun (f : α → Q) : ConvolutionAlgebra α Q := f

@[simp] theorem ofFun_apply (f : α → Q) (x : α) : ofFun f x = f x := rfl

@[ext] theorem ext {f g : ConvolutionAlgebra α Q} (h : ∀ x, f x = g x) : f = g := funext h

/-! ### Lattice structure (pointwise) -/

section Lattice

variable [CompleteLattice Q]

instance : CompleteLattice (ConvolutionAlgebra α Q) :=
  inferInstanceAs (CompleteLattice (α → Q))

theorem le_def {f g : ConvolutionAlgebra α Q} : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

theorem sSup_apply (s : Set (ConvolutionAlgebra α Q)) (x : α) :
    sSup s x = ⨆ f ∈ s, f x := by
  rw [iSup_subtype']
  exact _root_.sSup_apply (s := (s : Set (α → Q))) (a := x)

theorem iSup_apply {ι : Sort*} (F : ι → ConvolutionAlgebra α Q) (x : α) :
    (⨆ i, F i) x = ⨆ i, F i x :=
  _root_.iSup_apply

@[simp] theorem bot_apply (x : α) : (⊥ : ConvolutionAlgebra α Q) x = ⊥ := rfl

@[simp] theorem top_apply (x : α) : (⊤ : ConvolutionAlgebra α Q) x = ⊤ := rfl

theorem sup_apply (f g : ConvolutionAlgebra α Q) (x : α) : (f ⊔ g) x = f x ⊔ g x := rfl

theorem inf_apply (f g : ConvolutionAlgebra α Q) (x : α) : (f ⊓ g) x = f x ⊓ g x := rfl

end Lattice

/-! ### The convolution product -/

variable [partial_semigroup α]

/-- Convolution of `f` and `g`: `x` is split in every defined way as `y ++ z`, and the
products `f y * g z` are joined. This is the multiplication on `ConvolutionAlgebra α Q`. -/
def conv [Mul Q] [CompleteLattice Q] (f g : ConvolutionAlgebra α Q) : ConvolutionAlgebra α Q :=
  fun x => ⨆ (y : α) (z : α) (_ : y ## z ∧ partial_semigroup.mul y z = x), f y * g z

instance [Mul Q] [CompleteLattice Q] : Mul (ConvolutionAlgebra α Q) where
  mul := conv

theorem mul_def [Mul Q] [CompleteLattice Q] (f g : ConvolutionAlgebra α Q) :
    f * g = conv f g := rfl

theorem mul_apply [Mul Q] [CompleteLattice Q] (f g : ConvolutionAlgebra α Q) (x : α) :
    (f * g) x = ⨆ (y : α) (z : α) (_ : y ## z ∧ partial_semigroup.mul y z = x), f y * g z :=
  rfl

section ProtoNear

variable [Mul Q] [CompleteLattice Q]

instance [IsProtoNearQuantale Q] : IsProtoNearQuantale (ConvolutionAlgebra α Q) where
  sSup_distr s g := by
    ext x
    simp only [mul_apply, sSup_apply, iSup_apply, iSup_distr]
    apply le_antisymm
    · refine iSup_le fun y => iSup_le fun z => iSup_le fun h => iSup_le fun f =>
        iSup_le fun hf => ?_
      exact le_iSup₂_of_le f hf (le_iSup₂_of_le y z (le_iSup_of_le h le_rfl))
    · refine iSup_le fun f => iSup_le fun hf => iSup_le fun y => iSup_le fun z =>
        iSup_le fun h => ?_
      exact le_iSup₂_of_le y z (le_iSup_of_le h (le_iSup₂_of_le f hf le_rfl))

instance [IsProtoQuantale Q] : IsProtoQuantale (ConvolutionAlgebra α Q) where
  sSup_distl f s := by
    ext x
    simp only [mul_apply, sSup_apply, iSup_apply, iSup_distl]
    apply le_antisymm
    · refine iSup_le fun y => iSup_le fun z => iSup_le fun h => iSup_le fun g =>
        iSup_le fun hg => ?_
      exact le_iSup₂_of_le g hg (le_iSup₂_of_le y z (le_iSup_of_le h le_rfl))
    · refine iSup_le fun g => iSup_le fun hg => iSup_le fun y => iSup_le fun z =>
        iSup_le fun h => ?_
      exact le_iSup₂_of_le y z (le_iSup_of_le h (le_iSup₂_of_le g hg le_rfl))

end ProtoNear

/-! ### Associativity -/

section Semigroup

variable [Semigroup Q] [CompleteLattice Q] [IsProtoQuantale Q]

theorem conv_assoc (f g h : ConvolutionAlgebra α Q) :
    conv (conv f g) h = conv f (conv g h) := by
  change f * g * h = f * (g * h)
  ext x
  simp only [mul_apply, iSup_distr, iSup_distl]
  apply le_antisymm
  · refine iSup_le fun u => iSup_le fun w => iSup_le fun H₁ => iSup_le fun y =>
      iSup_le fun z => iSup_le fun H₂ => ?_
    obtain ⟨huw, hx⟩ := H₁
    obtain ⟨hyz, hu⟩ := H₂
    subst hx hu
    obtain ⟨hzw, hy⟩ := partial_semigroup.d_assoc.mpr ⟨hyz, huw⟩
    refine le_iSup₂_of_le y (partial_semigroup.mul z w) (le_iSup_of_le ⟨hy, ?_⟩ ?_)
    · exact partial_semigroup.mul_assoc hyz hy
    · exact le_iSup₂_of_le z w (le_iSup_of_le ⟨hzw, rfl⟩ (mul_assoc _ _ _).le)
  · refine iSup_le fun y => iSup_le fun v => iSup_le fun H₁ => iSup_le fun z =>
      iSup_le fun w => iSup_le fun H₂ => ?_
    obtain ⟨hyv, hx⟩ := H₁
    obtain ⟨hzw, hv⟩ := H₂
    subst hx hv
    obtain ⟨hyz, huw⟩ := partial_semigroup.d_assoc.mp ⟨hzw, hyv⟩
    refine le_iSup₂_of_le (partial_semigroup.mul y z) w (le_iSup_of_le ⟨huw, ?_⟩ ?_)
    · exact (partial_semigroup.mul_assoc hyz hyv).symm
    · exact le_iSup₂_of_le y z (le_iSup_of_le ⟨hyz, rfl⟩ (mul_assoc _ _ _).ge)

instance : Semigroup (ConvolutionAlgebra α Q) where
  mul_assoc := conv_assoc

end Semigroup

/-- The convolution algebra of a partial semigroup into a quantale is a quantale. -/
instance {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q] :
    IsQuantale (ConvolutionAlgebra α Q) :=
  IsProtoQuantale.toIsQuantale

/-! ### Units -/

section Monoid

variable [partial_monoid α] [Monoid Q] [CompleteLattice Q] [IsProtoQuantale Q]

instance : One (ConvolutionAlgebra α Q) where
  one x := ⨆ (_ : x ∈ partial_monoid.E), (1 : Q)

omit [IsProtoQuantale Q] in
theorem one_apply (x : α) :
    (1 : ConvolutionAlgebra α Q) x = ⨆ (_ : x ∈ partial_monoid.E), (1 : Q) := rfl

theorem one_conv (f : ConvolutionAlgebra α Q) : conv 1 f = f := by
  change 1 * f = f
  ext x
  simp only [mul_apply, one_apply, iSup_distr, one_mul]
  apply le_antisymm
  · refine iSup_le fun e => iSup_le fun z => iSup_le fun H => iSup_le fun he => ?_
    obtain ⟨hez, hx⟩ := H
    rw [← hx, partial_monoid.unit_addL he hez]
  · obtain ⟨e, he, hex⟩ := partial_monoid.unit_existL (x := x)
    exact le_iSup₂_of_le e x
      (le_iSup_of_le ⟨hex, partial_monoid.unit_addL he hex⟩ (le_iSup_of_le he le_rfl))

theorem conv_one (f : ConvolutionAlgebra α Q) : conv f 1 = f := by
  change f * 1 = f
  ext x
  simp only [mul_apply, one_apply, iSup_distl, mul_one]
  apply le_antisymm
  · refine iSup_le fun y => iSup_le fun e => iSup_le fun H => iSup_le fun he => ?_
    obtain ⟨hye, hx⟩ := H
    rw [← hx, partial_monoid.unit_addR he hye]
  · obtain ⟨e, he, hxe⟩ := partial_monoid.unit_existR (x := x)
    exact le_iSup₂_of_le x e
      (le_iSup_of_le ⟨hxe, partial_monoid.unit_addR he hxe⟩ (le_iSup_of_le he le_rfl))

instance : Monoid (ConvolutionAlgebra α Q) where
  one_mul := one_conv
  mul_one := conv_one

end Monoid

/-! ### Commutativity -/

section Comm

variable [commutative_partial_semigroup α] [CommSemigroup Q] [CompleteLattice Q]
  [IsProtoQuantale Q]

omit [IsProtoQuantale Q] in
theorem conv_comm (f g : ConvolutionAlgebra α Q) : conv f g = conv g f := by
  change f * g = g * f
  ext x
  simp only [mul_apply]
  apply le_antisymm <;>
  · refine iSup_le fun y => iSup_le fun z => iSup_le fun H => ?_
    obtain ⟨hyz, hx⟩ := H
    refine le_iSup₂_of_le z y (le_iSup_of_le
      ⟨commutative_partial_semigroup.D_commutative.mp hyz, ?_⟩ (mul_comm _ _).le)
    rw [← commutative_partial_semigroup.mul_commutative hyz, hx]

instance : CommSemigroup (ConvolutionAlgebra α Q) where
  mul_comm := conv_comm

end Comm

/-- With a unit and commutativity, a commutative monoid: so finite separating conjunctions are
`Finset.prod`. -/
instance [partial_monoid α] [commutative_partial_semigroup α] [CommMonoid Q] [CompleteLattice Q]
    [IsProtoQuantale Q] : CommMonoid (ConvolutionAlgebra α Q) where
  mul_comm := conv_comm

/-- Over a quantale, an ordered commutative monoid: Mathlib's lemmas for ordered monoids apply,
among them monotonicity of finite products (`Finset.prod_le_prod'`, used by `gcongr`). -/
instance [partial_monoid α] [commutative_partial_semigroup α] [CommMonoid Q] [CompleteLattice Q]
    [IsQuantale Q] : IsOrderedMonoid (ConvolutionAlgebra α Q) :=
  IsOrderedMonoid.of_mulLeftMono

end ConvolutionAlgebra

/-! ### Assertions -/

/-- Assertions over a partial semigroup of states: predicates with separating conjunction
as the product. -/
abbrev Assertion (α : Type) := ConvolutionAlgebra α Prop

/-- In `Assertion α`, the product is separating conjunction. -/
theorem Assertion.mul_apply {α : Type} [partial_semigroup α] (P R : Assertion α) (x : α) :
    (P * R) x ↔ ∃ y z, y ## z ∧ partial_semigroup.mul y z = x ∧ P y ∧ R z := by
  simp only [ConvolutionAlgebra.mul_apply, iSup_Prop_eq, prop_mul_def]
  aesop

end SepAlg
