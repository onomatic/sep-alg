import SepAlg.PartialMonoid
import Mathlib.Order.Concept
import Mathlib.Logic.Function.Conjugate

/-!
# Resources with bicommutant-closed bases

An alternative to `resource` (in `SepAlg.Resource`), where the basis of a resource is required
to equal its double commutant.

The construction is in two layers.

1. **Generic.** For any symmetric relation `R` on `M`, the polar (commutant) of `S : Set M` is
   `S' = {b | ∀ a ∈ S, R a b}`. The closed sets `S = S''` form a commutative partial monoid
   (`ClosedSet R`), with
   * compatibility `S ## T ↔ S ⊆ T'` (equivalently `T ⊆ S'`, by symmetry),
   * product the join `(S ∪ T)''`,
   * unit `∅''`.
   No property of `R` beyond symmetry is used.

2. **Functions.** With `R` the commutation relation `Function.Commute` on `α → α`,
   `closedResource α` pairs a point `f` with a closed basis containing it. Closed sets of
   functions contain `id` and are closed under composition, so the merged point `f ∘ g` lies
   in the merged basis automatically.

Compared with `resource`, merging closed bases yields the whole lattice join: for instance the
two field footprints of a record join to every function on the record. The cost is that a
closed basis containing an invertible map also contains its inverse.
-/

namespace SepAlg

/-- A symmetric relation, bundled with its proof of symmetry. -/
structure SymmRel (M : Type) where
  rel : M → M → Prop
  symm : ∀ {a b}, rel a b → rel b a

namespace SymmRel

variable {M : Type} (R : SymmRel M)

/-- The polar of `S` along `R`: everything related to all of `S`. For the commutation relation
this is the commutant. -/
def polar (S : Set M) : Set M := upperPolar R.rel S

variable {R} {S T : Set M}

theorem mem_polar {b : M} : b ∈ R.polar S ↔ ∀ a ∈ S, R.rel a b :=
  ⟨fun h _ ha => h ha, fun h a ha => h a ha⟩

/-- Compatibility is symmetric: `S ⊆ T'` iff `T ⊆ S'`. -/
theorem subset_polar_comm : S ⊆ R.polar T ↔ T ⊆ R.polar S :=
  ⟨fun h _ hb _ ha => R.symm (h ha hb), fun h _ ha _ hb => R.symm (h hb ha)⟩

@[gcongr] theorem polar_anti (h : S ⊆ T) : R.polar T ⊆ R.polar S := upperPolar_anti R.rel h

theorem subset_polar_polar (S : Set M) : S ⊆ R.polar (R.polar S) :=
  subset_polar_comm.mp subset_rfl

@[simp] theorem polar_polar_polar (S : Set M) : R.polar (R.polar (R.polar S)) = R.polar S :=
  Set.Subset.antisymm (polar_anti (subset_polar_polar S)) (subset_polar_polar _)

@[simp] theorem polar_union (S T : Set M) : R.polar (S ∪ T) = R.polar S ∩ R.polar T :=
  upperPolar_union R.rel S T

@[simp] theorem polar_empty : R.polar ∅ = Set.univ := upperPolar_empty R.rel

theorem polar_polar_union_left (S T : Set M) :
    R.polar (R.polar (R.polar (R.polar S) ∪ T)) = R.polar (R.polar (S ∪ T)) := by
  simp

theorem polar_polar_union_right (S T : Set M) :
    R.polar (R.polar (S ∪ R.polar (R.polar T))) = R.polar (R.polar (S ∪ T)) := by
  simp

end SymmRel

/-! ### Closed sets of a symmetric relation -/

/-- Sets equal to their double polar. -/
structure ClosedSet {M : Type} (R : SymmRel M) where
  /-- The underlying set. -/
  carrier : Set M
  closed : R.polar (R.polar carrier) = carrier

namespace ClosedSet

open SymmRel

variable {M : Type} {R : SymmRel M}

@[ext] theorem ext {S T : ClosedSet R} (h : S.carrier = T.carrier) : S = T := by
  cases S; cases T; cases h; rfl

/-- The smallest closed set containing `S`. -/
def closure (S : Set M) : ClosedSet R := ⟨R.polar (R.polar S), polar_polar_polar _⟩

@[simp] theorem closure_carrier (S : Set M) :
    (closure S : ClosedSet R).carrier = R.polar (R.polar S) := rfl

/-- Compatibility: `S ⊆ T'`. -/
def D (S T : ClosedSet R) : Prop := S.carrier ⊆ R.polar T.carrier

/-- Merge: the join `(S ∪ T)''`. -/
def mul (S T : ClosedSet R) : ClosedSet R := closure (S.carrier ∪ T.carrier)

/-- The least closed set, `∅''`. -/
def bot : ClosedSet R := closure ∅

theorem D_comm {S T : ClosedSet R} : D S T ↔ D T S := subset_polar_comm

theorem D_mul_right {x y z : ClosedSet R} : D x (mul y z) ↔ D x y ∧ D x z := by
  change x.carrier ⊆ R.polar (R.polar (R.polar (y.carrier ∪ z.carrier))) ↔ _
  rw [polar_polar_polar, polar_union, Set.subset_inter_iff]
  rfl

theorem D_mul_left {x y z : ClosedSet R} : D (mul x y) z ↔ D x z ∧ D y z := by
  rw [D_comm, D_mul_right, D_comm, D_comm (S := z)]

theorem mul_assoc' (x y z : ClosedSet R) : mul x (mul y z) = mul (mul x y) z := by
  ext1
  simp only [mul, closure_carrier, polar_polar_union_left, polar_polar_union_right,
    Set.union_assoc]

theorem mul_comm' (x y : ClosedSet R) : mul x y = mul y x := by
  ext1
  simp only [mul, closure_carrier, Set.union_comm]

theorem polar_bot : R.polar (bot : ClosedSet R).carrier = Set.univ := by
  change R.polar (R.polar (R.polar ∅)) = _
  rw [polar_polar_polar, polar_empty]

/-- Compatibility of two closures reduces to their generating sets. -/
theorem closure_D_closure_iff {A B : Set M} :
    D (closure A : ClosedSet R) (closure B) ↔ A ⊆ R.polar B := by
  change R.polar (R.polar A) ⊆ R.polar (R.polar (R.polar B)) ↔ _
  rw [polar_polar_polar, subset_polar_comm, polar_polar_polar, subset_polar_comm]

/-- The least closed set is contained in every closed set. -/
theorem bot_subset (S : ClosedSet R) : (bot : ClosedSet R).carrier ⊆ S.carrier := by
  rw [← S.closed]
  exact polar_anti (polar_anti (Set.empty_subset _))

theorem bot_D (S : ClosedSet R) : D bot S := by
  rw [D_comm, D, polar_bot]
  exact Set.subset_univ _

theorem bot_mul (S : ClosedSet R) : mul bot S = S := by
  ext1
  rw [mul, closure_carrier, polar_union, polar_bot, Set.univ_inter, S.closed]

instance : partial_semigroup (ClosedSet R) where
  D := D
  mul := mul
  d_assoc := by
    intro x y z
    rw [D_mul_right, D_mul_left]
    tauto
  mul_assoc _ _ := mul_assoc' _ _ _

theorem D_def (S T : ClosedSet R) : S ## T ↔ S.carrier ⊆ R.polar T.carrier := Iff.rfl

theorem mul_carrier (S T : ClosedSet R) :
    (partial_semigroup.mul S T).carrier = R.polar (R.polar (S.carrier ∪ T.carrier)) := rfl

instance : commutative_partial_semigroup (ClosedSet R) where
  D_commutative := D_comm
  mul_commutative _ := mul_comm' _ _

instance : partial_monoid (ClosedSet R) where
  E := {bot}
  unit_existL := ⟨bot, rfl, bot_D _⟩
  unit_existR {x} := ⟨bot, rfl, D_comm.mp (bot_D x)⟩
  unit_addL {x e} he _ := by
    rw [Set.mem_singleton_iff.mp he]
    exact bot_mul x
  unit_addR {x e} he _ := by
    rw [Set.mem_singleton_iff.mp he]
    exact (mul_comm' _ _).trans (bot_mul x)
  units_eq he he' _ := by
    rw [Set.mem_singleton_iff.mp he, Set.mem_singleton_iff.mp he']

example : pam (ClosedSet R) := inferInstance

end ClosedSet

/-! ### Closed bases of functions -/

/-- Commutation of endofunctions, as a symmetric relation. -/
def commuteRel (α : Type) : SymmRel (α → α) := ⟨Function.Commute, Function.Commute.symm⟩

section Commutant

variable {α : Type} {S : Set (α → α)}

theorem id_mem_polar : id ∈ (commuteRel α).polar S :=
  fun _ _ _ => rfl

theorem comp_mem_polar {f g : α → α} (hf : f ∈ (commuteRel α).polar S)
    (hg : g ∈ (commuteRel α).polar S) : f ∘ g ∈ (commuteRel α).polar S :=
  fun _ ha => (hf ha).comp_right (hg ha)

end Commutant

/-- A resource with a closed basis: a point `f` and a closed set of functions containing it. -/
def closedResource (α : Type) : Type :=
  {p : (α → α) × ClosedSet (commuteRel α) // p.1 ∈ p.2.carrier}

namespace closedResource

variable {α : Type}

def point (r : closedResource α) : α → α := r.1.1

def basis (r : closedResource α) : ClosedSet (commuteRel α) := r.1.2

theorem point_mem_basis (r : closedResource α) : r.point ∈ r.basis.carrier := r.2

@[ext] theorem ext {r s : closedResource α} (hp : r.point = s.point) (hb : r.basis = s.basis) :
    r = s :=
  Subtype.ext (Prod.ext hp hb)

theorem id_mem (S : ClosedSet (commuteRel α)) : id ∈ S.carrier := by
  rw [← S.closed]
  exact id_mem_polar

theorem comp_mem (S : ClosedSet (commuteRel α)) {f g : α → α} (hf : f ∈ S.carrier)
    (hg : g ∈ S.carrier) : f ∘ g ∈ S.carrier := by
  rw [← S.closed] at hf hg ⊢
  exact comp_mem_polar hf hg

/-- Merge: compose the points and join the bases. -/
def merge (r s : closedResource α) : closedResource α :=
  ⟨(r.point ∘ s.point, partial_semigroup.mul r.basis s.basis),
    comp_mem _ (f := r.point) (g := s.point)
      (SymmRel.subset_polar_polar _ (Or.inl r.point_mem_basis))
      (SymmRel.subset_polar_polar _ (Or.inr s.point_mem_basis))⟩

@[simp] theorem point_merge (r s : closedResource α) :
    (merge r s).point = r.point ∘ s.point := rfl

@[simp] theorem basis_merge (r s : closedResource α) :
    (merge r s).basis = partial_semigroup.mul r.basis s.basis := rfl

/-- The empty resource: point `id`, basis `∅''`. -/
def empty : closedResource α := ⟨(id, ClosedSet.bot), id_mem _⟩

instance : partial_semigroup (closedResource α) where
  D r s := r.basis ## s.basis
  mul := merge
  d_assoc := partial_semigroup.d_assoc (α := ClosedSet (commuteRel α))
  mul_assoc {x y z} _ _ := by
    ext1
    · rfl
    · exact ClosedSet.mul_assoc' _ _ _

theorem D_def (r s : closedResource α) : r ## s ↔ r.basis ## s.basis := Iff.rfl

instance : commutative_partial_semigroup (closedResource α) where
  D_commutative := ClosedSet.D_comm
  mul_commutative {x y} h := by
    ext1
    · exact funext ((h x.point_mem_basis y.point_mem_basis).symm)
    · exact ClosedSet.mul_comm' _ _

instance : partial_monoid (closedResource α) where
  E := {empty}
  unit_existL := ⟨empty, rfl, ClosedSet.bot_D _⟩
  unit_existR {x} := ⟨empty, rfl, ClosedSet.D_comm.mp (ClosedSet.bot_D x.basis)⟩
  unit_addL {x e} he _ := by
    rw [Set.mem_singleton_iff.mp he]
    ext1
    · rfl
    · exact ClosedSet.bot_mul x.basis
  unit_addR {x e} he h := by
    rw [Set.mem_singleton_iff.mp he]
    ext1
    · rfl
    · exact (ClosedSet.mul_comm' _ _).trans (ClosedSet.bot_mul x.basis)
  units_eq he he' _ := by
    rw [Set.mem_singleton_iff.mp he, Set.mem_singleton_iff.mp he']

example : pam (closedResource α) := inferInstance

end closedResource

end SepAlg
