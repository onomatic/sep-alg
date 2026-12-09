import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Kleene
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Tropical.Basic
import Mathlib.Order.Closure
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.FixedPoints
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Hom.CompleteLattice

/-!
# Quantales

Port of the AFP `Quantales` entry (Struth, 2018), theory `Quantales.thy`.
Independent of the partial semigroup layers.

## What Mathlib already provides (`Mathlib.Algebra.Order.Quantale`)

* `IsQuantale α` : mixin over `[Semigroup α] [CompleteLattice α]` with both
  `mul_sSup_distrib` and `sSup_mul_distrib`. This is the AFP `quantale` class.
* Residuals, scoped in `namespace Quantale`. Note the argument order differs from the AFP:
  * `x ⇨ₗ y = sSup {z | z * x ≤ y}` is AFP's `y ← x` (`fres`),
  * `x ⇨ᵣ y = sSup {z | x * z ≤ y}` is AFP's `x → y` (`bres`).
* `mul_iSup_distrib`, `iSup_mul_distrib`, `mul_sup_distrib`, `sup_mul_distrib`,
  `bot_mul`, `mul_bot`, monotonicity (`MulLeftMono`, `MulRightMono`), and the two
  Galois laws `leftMulResiduation_le_iff_mul_le`, `rightMulResiduation_le_iff_mul_le`.

## The AFP hierarchy in this file

Mathlib's residuals need a full `IsQuantale` (and so a `Semigroup`), which is too strong for the
weaker AFP classes, so we define our own `bres`/`fres` over `[Mul α] [CompleteLattice α]`.
They agree definitionally with Mathlib's under `IsQuantale` (`bres_eq_rightMulResiduation`,
`fres_eq_leftMulResiduation`).

Distributivity mixins, all over `[Mul α] [CompleteLattice α]` (no associativity):

| AFP class             | Lean                                  |
|-----------------------|---------------------------------------|
| `proto_near_quantale` | `IsProtoNearQuantale α`               |
| `proto_pre_quantale`  | `IsProtoPreQuantale α`                |
| `weak_proto_quantale` | `IsWeakProtoQuantale α`               |
| `proto_quantale`      | `IsProtoQuantale α`                   |

Instances: `IsProtoQuantale → IsWeakProtoQuantale → IsProtoPreQuantale → IsProtoNearQuantale`,
and Mathlib's `IsQuantale → IsProtoQuantale`. The converse `IsProtoQuantale.toIsQuantale` is a
definition, not an instance, to avoid an instance cycle.

The associative and unital AFP classes are combinations of mixins:

| AFP class                    | Lean                                                         |
|------------------------------|--------------------------------------------------------------|
| `near_quantale`              | `[Semigroup α] [CompleteLattice α] [IsProtoNearQuantale α]`  |
| `unital_near_quantale`       | `[Monoid α] [CompleteLattice α] [IsProtoNearQuantale α]`     |
| `pre_quantale`               | `[Semigroup α] [CompleteLattice α] [IsProtoPreQuantale α]`   |
| `unital_pre_quantale`        | `[Monoid α] [CompleteLattice α] [IsProtoPreQuantale α]`      |
| `weak_quantale`              | `[Semigroup α] [CompleteLattice α] [IsWeakProtoQuantale α]`  |
| `unital_weak_quantale`       | `[Monoid α] [CompleteLattice α] [IsWeakProtoQuantale α]`     |
| `quantale`                   | `[Semigroup α] [CompleteLattice α] [IsQuantale α]`           |
| `unital_quantale`            | `[Monoid α] [CompleteLattice α] [IsQuantale α]`              |
| `ab_quantale`                | `[CommSemigroup α] [CompleteLattice α] [IsQuantale α]`       |
| `distrib_quantale` / `bool_` | replace `CompleteLattice` by `Order.Frame` / `CompleteBooleanAlgebra` |

Residuation lemmas keep their AFP names, with AFP's `x → z` written `x ⊸ z` (`bres`) and
AFP's `z ← y` written `z ⟜ y` (`fres`).
-/

namespace SepAlg

/-! ### Distributivity mixins -/

/-- AFP `proto_near_quantale`: multiplication distributes over arbitrary joins on the left
argument, i.e. `(⨆ X) * y = ⨆ x ∈ X, x * y`. -/
class IsProtoNearQuantale (α : Type*) [Mul α] [CompleteLattice α] : Prop where
  sSup_distr (s : Set α) (y : α) : sSup s * y = ⨆ x ∈ s, x * y

/-- AFP `proto_pre_quantale`: additionally, multiplication sub-distributes over joins on
the right argument. -/
class IsProtoPreQuantale (α : Type*) [Mul α] [CompleteLattice α] : Prop
    extends IsProtoNearQuantale α where
  sSup_subdistl (x : α) (s : Set α) : ⨆ y ∈ s, x * y ≤ x * sSup s

/-- AFP `weak_proto_quantale`: multiplication distributes over nonempty joins on the right. -/
class IsWeakProtoQuantale (α : Type*) [Mul α] [CompleteLattice α] : Prop
    extends IsProtoNearQuantale α where
  weak_sSup_distl (x : α) {s : Set α} : s.Nonempty → x * sSup s = ⨆ y ∈ s, x * y

/-- AFP `proto_quantale`: multiplication distributes over arbitrary joins on both sides. -/
class IsProtoQuantale (α : Type*) [Mul α] [CompleteLattice α] : Prop
    extends IsProtoNearQuantale α where
  sSup_distl (x : α) (s : Set α) : x * sSup s = ⨆ y ∈ s, x * y

section Instances

variable {α : Type*} [Mul α] [CompleteLattice α]

instance (priority := 100) IsProtoQuantale.toIsWeakProtoQuantale [IsProtoQuantale α] :
    IsWeakProtoQuantale α where
  weak_sSup_distl x s _ := IsProtoQuantale.sSup_distl x s

instance (priority := 100) IsWeakProtoQuantale.toIsProtoPreQuantale [IsWeakProtoQuantale α] :
    IsProtoPreQuantale α where
  sSup_subdistl x s := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · rw [IsWeakProtoQuantale.weak_sSup_distl x hs]

end Instances

/-- Mathlib's quantales are AFP quantales. -/
instance (priority := 100) IsQuantale.toIsProtoQuantale {α : Type*} [Semigroup α]
    [CompleteLattice α] [IsQuantale α] : IsProtoQuantale α where
  sSup_distr _ _ := sSup_mul_distrib
  sSup_distl _ _ := mul_sSup_distrib

/-- An associative proto-quantale is a Mathlib quantale. Not an instance, to avoid a cycle
with `IsQuantale.toIsProtoQuantale`. -/
abbrev IsProtoQuantale.toIsQuantale {α : Type*} [Semigroup α] [CompleteLattice α]
    [IsProtoQuantale α] : IsQuantale α where
  mul_sSup_distrib := IsProtoQuantale.sSup_distl
  sSup_mul_distrib := IsProtoNearQuantale.sSup_distr

/-! ### Residuals -/

section Residuals

variable {α : Type*} [Mul α] [CompleteLattice α]

/-- AFP `bres`, written `x → z` there: the greatest `y` with `x * y ≤ z`
(once `x * ·` preserves joins). -/
def bres (x z : α) : α := sSup {y | x * y ≤ z}

/-- AFP `fres`, written `z ← y` there: the greatest `x` with `x * y ≤ z`. -/
def fres (z y : α) : α := sSup {x | x * y ≤ z}

@[inherit_doc] infixr:60 " ⊸ " => bres
@[inherit_doc] infixl:60 " ⟜ " => fres

end Residuals

theorem bres_eq_rightMulResiduation {α : Type*} [Semigroup α] [CompleteLattice α]
    [IsQuantale α] (x y : α) : x ⊸ y = Quantale.rightMulResiduation x y := rfl

theorem fres_eq_leftMulResiduation {α : Type*} [Semigroup α] [CompleteLattice α]
    [IsQuantale α] (x y : α) : y ⟜ x = Quantale.leftMulResiduation x y := rfl

/-! ### `proto_near_quantale` -/

section ProtoNear

variable {α : Type*} {ι : Sort*} [Mul α] [CompleteLattice α] [IsProtoNearQuantale α]
variable {x y z w : α}

theorem sSup_distr (s : Set α) (y : α) : sSup s * y = ⨆ x ∈ s, x * y :=
  IsProtoNearQuantale.sSup_distr s y

theorem iSup_distr (f : ι → α) (y : α) : (⨆ i, f i) * y = ⨆ i, f i * y := by
  rw [iSup, sSup_distr, iSup_range]

theorem sup_distr : (x ⊔ y) * z = x * z ⊔ y * z := by
  rw [← sSup_pair, sSup_distr, iSup_pair]

@[simp] theorem mult_botl : ⊥ * x = ⊥ := by
  rw [← sSup_empty, sSup_distr]
  simp

theorem mult_isor (h : x ≤ y) : x * z ≤ y * z := by
  have : y * z = x * z ⊔ y * z := by rw [← sup_distr, sup_of_le_right h]
  rw [this]
  exact le_sup_left

theorem Inf_subdistr (s : Set α) (y : α) : sInf s * y ≤ ⨅ x ∈ s, x * y :=
  le_iInf₂ fun _ hx => mult_isor (sInf_le hx)

omit [IsProtoNearQuantale α] in
theorem bres_galois_imp (h : x * y ≤ z) : y ≤ x ⊸ z := le_sSup h

theorem fres_galois : x * y ≤ z ↔ x ≤ z ⟜ y := by
  refine ⟨fun h => le_sSup h, fun h => (mult_isor h).trans ?_⟩
  rw [fres, sSup_distr]
  exact iSup₂_le fun _ hw => hw

theorem fres_adj (y : α) : GaloisConnection (· * y) (· ⟜ y) := fun _ _ => fres_galois

theorem fres_canc1 : (y ⟜ x) * x ≤ y := fres_galois.mpr le_rfl

theorem fres_canc2 : y ≤ (y * x) ⟜ x := fres_galois.mp le_rfl

theorem inf_fres : y * x = sInf {z | y ≤ z ⟜ x} :=
  le_antisymm (le_sInf fun _ hz => fres_galois.mpr hz) (sInf_le fres_canc2)

omit [IsProtoNearQuantale α] in
@[gcongr] theorem bres_iso (h : x ≤ y) : z ⊸ x ≤ z ⊸ y :=
  sSup_le_sSup fun _ (hw : z * _ ≤ x) => (hw.trans h : z * _ ≤ y)

@[gcongr] theorem bres_anti (h : x ≤ y) : y ⊸ z ≤ x ⊸ z :=
  sSup_le_sSup fun _ (hw : y * _ ≤ z) => ((mult_isor h).trans hw : x * _ ≤ z)

omit [IsProtoNearQuantale α] in
@[gcongr] theorem fres_iso (h : x ≤ y) : x ⟜ z ≤ y ⟜ z :=
  sSup_le_sSup fun _ (hw : _ * z ≤ x) => (hw.trans h : _ * z ≤ y)

omit [IsProtoNearQuantale α] in
@[simp] theorem bres_top_top : (⊤ : α) ⊸ ⊤ = ⊤ :=
  top_unique (le_sSup (show (⊤ : α) * ⊤ ≤ ⊤ from le_top))

omit [IsProtoNearQuantale α] in
@[simp] theorem fres_top_top : (⊤ : α) ⟜ ⊤ = ⊤ :=
  top_unique (le_sSup (show (⊤ : α) * ⊤ ≤ ⊤ from le_top))

@[simp] theorem bres_bot_bot : (⊥ : α) ⊸ ⊥ = ⊤ :=
  top_unique (le_sSup (show (⊥ : α) * ⊤ ≤ ⊥ by rw [mult_botl]))

theorem left_sided_localp (h : ⊤ * y = y) : x * y ≤ y :=
  calc x * y ≤ ⊤ * y := mult_isor le_top
    _ = y := h

theorem fres_sol : (y ⟜ x) * x = y ↔ ∃ z, z * x = y := by
  refine ⟨fun h => ⟨_, h⟩, fun ⟨z, hz⟩ => le_antisymm fres_canc1 ?_⟩
  calc y = z * x := hz.symm
    _ ≤ (y ⟜ x) * x := mult_isor (fres_galois.mp hz.le)

theorem sol_fres : (y * x) ⟜ x = y ↔ ∃ z, y = z ⟜ x := by
  refine ⟨fun h => ⟨y * x, h.symm⟩, fun ⟨z, hz⟩ => le_antisymm ?_ fres_canc2⟩
  have h1 : y * x ≤ z := by rw [hz]; exact fres_canc1
  exact (fres_iso h1).trans hz.ge

end ProtoNear

/-! ### `proto_pre_quantale` -/

section ProtoPre

variable {α : Type*} [Mul α] [CompleteLattice α] [IsProtoPreQuantale α]
variable {x y z : α}

theorem sSup_subdistl (x : α) (s : Set α) : ⨆ y ∈ s, x * y ≤ x * sSup s :=
  IsProtoPreQuantale.sSup_subdistl x s

theorem sup_subdistl : x * y ⊔ x * z ≤ x * (y ⊔ z) := by
  have := sSup_subdistl x {y, z}
  rwa [iSup_pair, sSup_pair] at this

theorem mult_isol (h : x ≤ y) : z * x ≤ z * y := by
  have := sup_subdistl (x := z) (y := x) (z := y)
  rw [sup_of_le_right h] at this
  exact le_sup_left.trans this

theorem Inf_subdistl (x : α) (s : Set α) : x * sInf s ≤ ⨅ y ∈ s, x * y :=
  le_iInf₂ fun _ hy => mult_isol (sInf_le hy)

@[gcongr] theorem fres_anti (h : x ≤ y) : z ⟜ y ≤ z ⟜ x :=
  sSup_le_sSup fun _ (hw : _ * y ≤ z) => ((mult_isol h).trans hw : _ * x ≤ z)

end ProtoPre

/-! ### `weak_proto_quantale` -/

section WeakProto

variable {α : Type*} [Mul α] [CompleteLattice α] [IsWeakProtoQuantale α]
variable {x y z : α}

theorem weak_sSup_distl (x : α) {s : Set α} (hs : s.Nonempty) :
    x * sSup s = ⨆ y ∈ s, x * y :=
  IsWeakProtoQuantale.weak_sSup_distl x hs

theorem sup_distl : x * (y ⊔ z) = x * y ⊔ x * z := by
  rw [← sSup_pair, weak_sSup_distl x (Set.insert_nonempty _ _), iSup_pair]

end WeakProto

/-! ### `proto_quantale` -/

section Proto

variable {α : Type*} {ι : Sort*} [Mul α] [CompleteLattice α] [IsProtoQuantale α]
variable {x y z : α}

theorem sSup_distl (x : α) (s : Set α) : x * sSup s = ⨆ y ∈ s, x * y :=
  IsProtoQuantale.sSup_distl x s

theorem iSup_distl (x : α) (f : ι → α) : x * (⨆ i, f i) = ⨆ i, x * f i := by
  rw [iSup, sSup_distl, iSup_range]

@[simp] theorem mult_botr : x * ⊥ = ⊥ := by
  rw [← sSup_empty, sSup_distl]
  simp

theorem bres_galois : x * y ≤ z ↔ y ≤ x ⊸ z := by
  refine ⟨bres_galois_imp, fun h => (mult_isol h).trans ?_⟩
  rw [bres, sSup_distl]
  exact iSup₂_le fun _ hw => hw

theorem bres_adj (x : α) : GaloisConnection (x * ·) (x ⊸ ·) := fun _ _ => bres_galois

theorem bres_canc1 : x * (x ⊸ y) ≤ y := bres_galois.mpr le_rfl

theorem bres_canc2 : y ≤ x ⊸ (x * y) := bres_galois.mp le_rfl

theorem inf_bres : x * y = sInf {z | y ≤ x ⊸ z} :=
  le_antisymm (le_sInf fun _ hz => bres_galois.mpr hz) (sInf_le bres_canc2)

theorem bres_sol : x * (x ⊸ y) = y ↔ ∃ z, x * z = y := by
  refine ⟨fun h => ⟨_, h⟩, fun ⟨z, hz⟩ => le_antisymm bres_canc1 ?_⟩
  calc y = x * z := hz.symm
    _ ≤ x * (x ⊸ y) := mult_isol (bres_galois.mp hz.le)

theorem sol_bres : x ⊸ (x * y) = y ↔ ∃ z, y = x ⊸ z := by
  refine ⟨fun h => ⟨x * y, h.symm⟩, fun ⟨z, hz⟩ => le_antisymm ?_ bres_canc2⟩
  have h1 : x * y ≤ z := by rw [hz]; exact bres_canc1
  exact (bres_iso h1).trans hz.ge

/-- AFP `bres_fres_clop`: `x ↦ y ← (x → y)` is a closure operator. -/
def bres_fres_clop (y : α) : ClosureOperator α :=
  ClosureOperator.mk₂ (fun x => y ⟜ (x ⊸ y)) (fun _ => fres_galois.mp bres_canc1)
    fun _ _ h => fres_anti (bres_galois.mp (fres_galois.mpr h))

/-- AFP `fres_bres_clop`: `x ↦ (y ← x) → y` is a closure operator. -/
def fres_bres_clop (y : α) : ClosureOperator α :=
  ClosureOperator.mk₂ (fun x => (y ⟜ x) ⊸ y) (fun _ => bres_galois.mp fres_canc1)
    fun _ _ h => bres_anti (fres_galois.mp (bres_galois.mpr h))

@[simp] theorem bres_fres_clop_apply (x y : α) : bres_fres_clop y x = y ⟜ (x ⊸ y) := rfl

@[simp] theorem fres_bres_clop_apply (x y : α) : fres_bres_clop y x = (y ⟜ x) ⊸ y := rfl

end Proto

/-! ### `near_quantale` and `unital_near_quantale` -/

section Near

variable {α : Type*} [Semigroup α] [CompleteLattice α] [IsProtoNearQuantale α]
variable {x y z : α}

theorem fres_curry : (z ⟜ y) ⟜ x = z ⟜ (x * y) :=
  eq_of_forall_le_iff fun _ => by simp only [← fres_galois, mul_assoc]

end Near

section UnitalNear

variable {α : Type*} [Monoid α] [CompleteLattice α] [IsProtoNearQuantale α]
variable {x : α}

/-- AFP `le_top` (renamed to avoid clashing with Mathlib's `le_top`). -/
theorem le_top_mul : x ≤ ⊤ * x :=
  calc x = 1 * x := (one_mul x).symm
    _ ≤ ⊤ * x := mult_isor le_top

@[simp] theorem top_times_top : (⊤ : α) * ⊤ = ⊤ := top_unique le_top_mul

omit [IsProtoNearQuantale α] in
theorem bres_one : 1 ≤ x ⊸ x := bres_galois_imp (by rw [mul_one])

theorem fres_one : 1 ≤ x ⟜ x := fres_galois.mp (by rw [one_mul])

end UnitalNear

/-! ### `pre_quantale` -/

section Pre

variable {α : Type*} [Semigroup α] [CompleteLattice α] [IsProtoPreQuantale α]
variable {x y z : α}

theorem fres_interchange : z * (x ⟜ y) ≤ (z * x) ⟜ y :=
  fres_galois.mp (by rw [mul_assoc]; exact mult_isol fres_canc1)

end Pre

/-! ### `quantale` -/

section Quantale

variable {α : Type*} [Semigroup α] [CompleteLattice α] [IsProtoQuantale α]
variable {x y z : α}

@[simp] theorem fres_bot_bot : (⊥ : α) ⟜ ⊥ = ⊤ :=
  top_unique (le_sSup (show (⊤ : α) * ⊥ ≤ ⊥ by rw [mult_botr]))

theorem bres_interchange : (x ⊸ y) * z ≤ x ⊸ (y * z) :=
  bres_galois.mp (by rw [← mul_assoc]; exact mult_isor bres_canc1)

theorem bres_curry : x ⊸ (y ⊸ z) = (y * x) ⊸ z :=
  eq_of_forall_le_iff fun _ => by simp only [← bres_galois, mul_assoc]

theorem fres_bres : x ⊸ (y ⟜ z) = (x ⊸ y) ⟜ z :=
  eq_of_forall_le_iff fun _ => by simp only [← bres_galois, ← fres_galois, mul_assoc]

end Quantale

/-! ### `ab_quantale` -/

section Ab

variable {α : Type*} [CommSemigroup α] [CompleteLattice α]

theorem bres_fres_eq (x y : α) : x ⊸ y = y ⟜ x := by
  simp only [bres, fres, mul_comm x]

end Ab

end SepAlg
