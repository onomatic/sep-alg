import SepAlg.Embedding

/-!
# Closed resources with idempotent points

`idemResource α` restricts `closedResource α` to resources whose point is idempotent. A point
then describes a proposition about the current state (its fixed points, which equal its range),
rather than a transformation.

## Merging

Commuting idempotents compose to an idempotent, so compatible resources merge exactly as in
`closedResource`. The product of a partial semigroup is total, though, and the composite of
incompatible idempotents need not be idempotent. For incompatible pairs we therefore keep the
left point (`mulPoint`). Bases always merge as the join, so compatibility is exactly as in
`closedResource`, and the choice for incompatible pairs is never observed by the partial
monoid laws.

## Main results

* `idemResource α` is a `pam` and a `PointedResource`.
* `states_mul` : for compatible `r` and `s`, `states (r * s) = states r ∩ states s`. The
  embedding of single resources is exact, not just an inclusion.
* `states_eq_fixed` : the image and fixpoint readings coincide.
-/

namespace SepAlg

/-- Closed resources whose point is idempotent. -/
def idemResource (α : Type) : Type :=
  {r : closedResource α // r.point ∘ r.point = r.point}

namespace idemResource

open closedResource

variable {α : Type}

/-- The point of a resource. -/
def point (r : idemResource α) : α → α := r.1.point

/-- The basis of a resource. -/
def basis (r : idemResource α) : ClosedSet (commuteRel α) := r.1.basis

theorem point_idem (r : idemResource α) : r.point ∘ r.point = r.point := r.2

theorem point_idem_apply (r : idemResource α) (x : α) : r.point (r.point x) = r.point x :=
  congrFun r.point_idem x

theorem point_mem_basis (r : idemResource α) : r.point ∈ r.basis.carrier := r.1.point_mem_basis

@[ext] theorem ext {r s : idemResource α} (hp : r.point = s.point) (hb : r.basis = s.basis) :
    r = s :=
  Subtype.ext (closedResource.ext hp hb)

/-- Compatibility, as for closed resources: the bases commute. -/
def D (r s : idemResource α) : Prop := r.1 ## s.1

theorem D_iff (r s : idemResource α) : D r s ↔ r.basis.carrier ⊆
    (commuteRel α).polar s.basis.carrier := Iff.rfl

theorem commute_of_D {r s : idemResource α} (h : D r s) : Function.Commute r.point s.point :=
  (h r.point_mem_basis s.point_mem_basis).symm

open Classical in
/-- The merged point: the composite for compatible resources, and the left point otherwise. -/
noncomputable def mulPoint (r s : idemResource α) : α → α :=
  if D r s then r.point ∘ s.point else r.point

theorem mulPoint_of_D {r s : idemResource α} (h : D r s) : mulPoint r s = r.point ∘ s.point := by
  simp [mulPoint, h]

theorem mulPoint_of_not_D {r s : idemResource α} (h : ¬ D r s) : mulPoint r s = r.point := by
  simp [mulPoint, h]

theorem mulPoint_idem (r s : idemResource α) : mulPoint r s ∘ mulPoint r s = mulPoint r s := by
  by_cases h : D r s
  · rw [mulPoint_of_D h]
    funext x
    have hc := commute_of_D h
    simp only [Function.comp_apply]
    rw [← hc (s.point x), s.point_idem_apply, r.point_idem_apply]
  · rw [mulPoint_of_not_D h, r.point_idem]

theorem mulPoint_mem (r s : idemResource α) :
    mulPoint r s ∈ (partial_semigroup.mul r.basis s.basis).carrier := by
  have hr : r.point ∈ (partial_semigroup.mul r.basis s.basis).carrier :=
    SymmRel.subset_polar_polar _ (Or.inl r.point_mem_basis)
  by_cases h : D r s
  · rw [mulPoint_of_D h]
    exact closedResource.comp_mem _ hr
      (SymmRel.subset_polar_polar _ (Or.inr s.point_mem_basis))
  · rw [mulPoint_of_not_D h]
    exact hr

/-- Merge: join the bases, and compose the points when compatible. -/
noncomputable def mul (r s : idemResource α) : idemResource α :=
  ⟨⟨(mulPoint r s, partial_semigroup.mul r.basis s.basis), mulPoint_mem r s⟩, mulPoint_idem r s⟩

@[simp] theorem point_mul (r s : idemResource α) : (mul r s).point = mulPoint r s := rfl

@[simp] theorem basis_mul (r s : idemResource α) :
    (mul r s).basis = partial_semigroup.mul r.basis s.basis := rfl

theorem D_mul_right {x y z : idemResource α} : D x (mul y z) ↔ D x y ∧ D x z :=
  ClosedSet.D_mul_right

theorem D_mul_left {x y z : idemResource α} : D (mul x y) z ↔ D x z ∧ D y z :=
  ClosedSet.D_mul_left

theorem D_comm {x y : idemResource α} : D x y ↔ D y x := ClosedSet.D_comm

/-- The empty resource. -/
def empty : idemResource α := ⟨closedResource.empty, rfl⟩

theorem empty_D (r : idemResource α) : D empty r := ClosedSet.bot_D _

noncomputable instance : partial_semigroup (idemResource α) where
  D := D
  mul := mul
  d_assoc {x y z} := by
    rw [D_mul_right, D_mul_left]
    tauto
  mul_assoc {x y z} hxy hxyz := by
    change D x (mul y z) at hxyz
    rw [D_mul_right] at hxyz
    ext1
    · change mulPoint x (mul y z) = mulPoint (mul x y) z
      rw [mulPoint_of_D (D_mul_right.mpr hxyz)]
      by_cases hyz : D y z
      · rw [mulPoint_of_D (D_mul_left.mpr ⟨hxyz.2, hyz⟩), point_mul, point_mul,
          mulPoint_of_D hyz, mulPoint_of_D hxy]
        rfl
      · rw [mulPoint_of_not_D (fun h => hyz (D_mul_left.mp h).2), point_mul, point_mul,
          mulPoint_of_not_D hyz, mulPoint_of_D hxy]
    · exact ClosedSet.mul_assoc' _ _ _

theorem D_def (r s : idemResource α) : r ## s ↔ D r s := Iff.rfl

theorem mul_def (r s : idemResource α) : partial_semigroup.mul r s = mul r s := rfl

noncomputable instance : commutative_partial_semigroup (idemResource α) where
  D_commutative := D_comm
  mul_commutative {x y} h := by
    ext1
    · change mulPoint x y = mulPoint y x
      rw [mulPoint_of_D h, mulPoint_of_D (D_comm.mp h)]
      exact funext (commute_of_D h)
    · exact ClosedSet.mul_comm' _ _

theorem empty_mul (r : idemResource α) : mul empty r = r := by
  ext1
  · rw [point_mul, mulPoint_of_D (empty_D r)]
    rfl
  · exact ClosedSet.bot_mul _

noncomputable instance : partial_monoid (idemResource α) where
  E := {empty}
  unit_existL := ⟨empty, rfl, empty_D _⟩
  unit_existR {x} := ⟨empty, rfl, D_comm.mp (empty_D x)⟩
  unit_addL {x e} he _ := by
    rw [Set.mem_singleton_iff.mp he]
    exact empty_mul x
  unit_addR {x e} he h := by
    rw [Set.mem_singleton_iff.mp he] at h ⊢
    exact (commutative_partial_semigroup.mul_commutative h).trans (empty_mul x)
  units_eq he he' _ := by
    rw [Set.mem_singleton_iff.mp he, Set.mem_singleton_iff.mp he']

instance : Inhabited (idemResource α) := ⟨empty⟩

noncomputable instance : PointedResource (idemResource α) α where
  point := point
  point_mul h := mulPoint_of_D h
  point_unit he := by
    rw [Set.mem_singleton_iff.mp he]
    rfl
  commute_of_D h := commute_of_D h

noncomputable example : pam (idemResource α) := inferInstance

/-! ### The exact embedding -/

open PointedResource

/-- For an idempotent point, the image and fixpoint readings agree. -/
theorem states_eq_fixed (r : idemResource α) :
    states r = {a | r.point a = a} := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    exact r.point_idem_apply b
  · intro h
    exact ⟨a, h⟩

/-- Merging compatible resources intersects the states they describe. -/
theorem states_mul {r s : idemResource α} (h : r ## s) :
    states (partial_semigroup.mul r s) = states r ∩ states s := by
  rw [states_eq_fixed, states_eq_fixed, states_eq_fixed]
  change {a | mulPoint r s a = a} = _
  rw [mulPoint_of_D h]
  ext a
  simp only [Function.comp_apply, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro ha
    have hr : r.point a = a := by rw [← ha, r.point_idem_apply]
    refine ⟨hr, ?_⟩
    rw [← ha, ← commute_of_D h, s.point_idem_apply]
  · rintro ⟨hr, hs⟩
    rw [hs, hr]

end idemResource

end SepAlg
