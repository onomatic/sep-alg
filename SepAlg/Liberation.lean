import SepAlg.RelResource

/-!
# Liberation of an atomic step by septraction

Meinicke and Hayes (*Handling localisation in rely/guarantee concurrency: an algebraic
approach*, eq. 33) liberate a variable `x` in a relation `Q` by composing with the relation
`H` that changes `x` arbitrarily and nothing else, on both sides:

    E_x Q = H ; Q ; H.

This file computes the same relation with separation logic over relational resources, where
`x` is the focus of a lawful lens `l`.

* A step `Q` is the assertion `stepA Q`: resources with the full basis (permission to do
  anything) whose point is contained in `Q` (what the step actually does).
* `own l` is the assertion that owns the focus, with any point; `ownNE l` requires the point to
  be non-empty.
* Liberation is `lib l R = ownNE l ∗ (ownNE l -⊛ R)`: remove the focus-part, and put back an
  arbitrary one.

## Main results

* `lib_points` : a pair is in the point of some resource satisfying the liberated assertion
  exactly when it is in `H ; Q ; H`.
* `ownNE_precise` : owning the focus with a non-empty point is precise: the remainder of a
  split is determined. So `lib` is idempotent (`lib_lib`), by cancellation and reverse modus
  ponens, with no closure form needed.
* The constrainer reading `cyl r = point r ; ⋃ basis′`: a resource constrains only its own part
  of a step. Separating conjunction maps into intersection, `cyl (y ∗ z) ≤ cyl y ⊓ cyl z`
  (`cyl_mul_le_left/right`), with equality for the focus and the rest (`cyl_inf_le`): a joint
  step is the intersection of what each part says. And liberation is septraction alone,
  `⋃ cyl (ownNE l -⊛ stepA Q) = H ; Q ; H` (`lib_cyl`).
* `basis_mul_polar` : the basis of the focus and its commutant together generate every
  relation, so a step with the full basis always splits into a focus-part and a rest.

The septraction uses `ownNE`, not `own`: the empty relation is in every basis and is absorbing
for composition, so with an empty focus-part every remainder would vacuously combine into the
step. A non-empty focus-part ties the remainder to a pair of the step (`sound`).
-/

namespace SepAlg.RelLens

open Optics Endorel

variable {σ a : Type} (l : LawfulLens σ a)

/-! ### The relations -/

/-- Change the focus arbitrarily, nothing else. -/
def havoc : Endorel σ := fun s u => u = l.set s (l.get u)

/-- Liberation of the focus in a relation, as in Meinicke and Hayes. -/
def libRel (Q : Endorel σ) : Endorel σ := comp (comp (havoc l) Q) (havoc l)

variable {l}

theorem havoc_refl (s : σ) : havoc l s s := (l.set_get s).symm

theorem havoc_trans {s m u : σ} (h₁ : havoc l s m) (h₂ : havoc l m u) : havoc l s u := by
  unfold havoc at *
  rw [h₂, h₁, l.set_set, l.get_set]

theorem havoc_set (s : σ) (b : a) : havoc l s (l.set s b) := by
  unfold havoc
  rw [l.get_set]

theorem havoc_set' (t : σ) (b : a) : havoc l (l.set t b) t := by
  unfold havoc
  rw [l.set_set, l.set_get]

theorem havoc_eq_over : havoc l = over l fun _ _ => True := by
  funext s u
  apply propext
  constructor
  · intro h
    exact ⟨l.get u, trivial, h⟩
  · rintro ⟨b, -, rfl⟩
    exact havoc_set s b

theorem havoc_mem_basis : havoc l ∈ (basis l).carrier := by
  rw [havoc_eq_over]
  exact SymmRel.subset_polar_polar _ ⟨_, rfl⟩

theorem move_mem_basis (a₀ a₁ : a) : move l a₀ a₁ ∈ (basis l).carrier :=
  SymmRel.subset_polar_polar _ (move_mem_footprint a₀ a₁)

/-! ### Focus-ignoring relations used as probes -/

variable (l) in
/-- Keep the focus, replace the rest by that of `p`. -/
def restTo (p : σ) : Endorel σ := fun u w => w = l.set p (l.get u)

theorem restTo_ignores (p : σ) : Ignores l (restTo l p) := by
  refine ⟨fun {u w} h => ?_, fun {u w} b h => ?_⟩
  · rw [h, l.get_set]
  · show l.set w b = l.set p (l.get (l.set u b))
    rw [h, l.set_set, l.get_set]

variable (l) in
/-- The test that the rest is that of `p`. -/
def restTest (p : σ) : Endorel σ := fun u w => u = w ∧ l.set u (l.get p) = p

theorem restTest_ignores (p : σ) : Ignores l (restTest l p) := by
  refine ⟨fun {u w} h => by rw [h.1], fun {u w} b h => ⟨by rw [h.1], ?_⟩⟩
  rw [l.set_set]
  exact h.2

/-- A relation in the basis never changes the rest. -/
theorem havoc_of_mem_basis {y : Endorel σ} (hy : y ∈ (basis l).carrier) {s m : σ}
    (h : y s m) : havoc l s m := by
  have hc := rel_mem_polar.mp (mem_polar_basis_of_ignores (restTest_ignores (l := l) s)) y hy
  have : comp (restTest l s) y s m := ⟨s, ⟨rfl, l.set_get s⟩, h⟩
  rw [← hc] at this
  obtain ⟨m', hm', rfl, hrest⟩ := this
  unfold havoc
  conv_rhs => rw [← hrest]
  rw [l.set_set, l.set_get]

/-- A relation in the basis acts the same on every rest. -/
theorem basis_move {y : Endorel σ} (hy : y ∈ (basis l).carrier) {s₀ t₀ : σ} (h : y s₀ t₀)
    (p : σ) : y (l.set p (l.get s₀)) (l.set p (l.get t₀)) := by
  have hc := rel_mem_polar.mp (mem_polar_basis_of_ignores (restTo_ignores (l := l) p)) y hy
  have : comp y (restTo l p) s₀ (l.set p (l.get t₀)) := ⟨t₀, h, rfl⟩
  rw [hc] at this
  obtain ⟨u, rfl, hu⟩ := this
  exact hu

/-! ### The basis of the focus and its commutant generate everything -/

/-- A relation commuting with every move and every block of `y` commutes with `y`. -/
theorem comm_of_moves_blocks {x y : Endorel σ}
    (hmove : ∀ a₀ a₁ : a, comp (move l a₀ a₁) x = comp x (move l a₀ a₁))
    (hblock : ∀ a₀ a₁ : a, comp (block l y a₀ a₁) x = comp x (block l y a₀ a₁)) :
    comp y x = comp x y := by
  funext s t
  apply propext
  constructor
  · rintro ⟨z, hyz, hzt⟩
    obtain ⟨w, hb, hm⟩ := le_block (l := l) hyz
    have : comp (move l (l.get s) (l.get z)) x w t := ⟨z, hm, hzt⟩
    rw [hmove] at this
    obtain ⟨m, hxm, hmt⟩ := this
    have : comp (block l y (l.get s) (l.get z)) x s m := ⟨w, hb, hxm⟩
    rw [hblock] at this
    obtain ⟨n, hxn, hnm⟩ := this
    exact ⟨n, hxn, block_le ⟨m, hnm, hmt⟩⟩
  · rintro ⟨n, hxn, hyn⟩
    obtain ⟨w, hb, hm⟩ := le_block (l := l) hyn
    have : comp x (block l y (l.get n) (l.get t)) s w := ⟨n, hxn, hb⟩
    rw [← hblock] at this
    obtain ⟨m, hbm, hxm⟩ := this
    have : comp x (move l (l.get n) (l.get t)) m t := ⟨w, hxm, hm⟩
    rw [← hmove] at this
    obtain ⟨k, hmk, hxk⟩ := this
    exact ⟨k, block_le ⟨m, hbm, hmk⟩, hxk⟩

variable (l) in
/-- The commutant of the basis, as a closed set. -/
def restBasis : ClosedSet (relCommuteRel σ) :=
  ClosedSet.closure ((relCommuteRel σ).polar (basis l).carrier)

theorem restBasis_carrier :
    (restBasis l).carrier = (relCommuteRel σ).polar (basis l).carrier := by
  rw [restBasis, ClosedSet.closure_carrier, SymmRel.polar_polar_polar]

theorem basis_D_restBasis : basis l ## restBasis l := by
  show (basis l).carrier ⊆ _
  rw [restBasis_carrier]
  exact SymmRel.subset_polar_polar _

/-- The focus and the rest together own every relation. -/
theorem basis_mul_polar :
    (partial_semigroup.mul (basis l) (restBasis l)).carrier = Set.univ := by
  refine Set.eq_univ_of_forall fun y => ?_
  show y ∈ (relCommuteRel σ).polar (relCommuteRel σ |>.polar _)
  refine rel_mem_polar.mpr fun x hx => ?_
  rw [SymmRel.polar_union, restBasis_carrier] at hx
  refine (comm_of_moves_blocks (l := l) (fun a₀ a₁ => ?_) (fun a₀ a₁ => ?_)).symm
  · exact (rel_mem_polar.mp hx.1 _ (move_mem_basis a₀ a₁))
  · exact (rel_mem_polar.mp hx.2 _ (mem_polar_basis_of_ignores (block_ignores y a₀ a₁)))

/-! ### The assertions -/

variable (l) in
/-- Owning the focus, with any point. -/
def own : Assertion (relResource σ) := ConvolutionAlgebra.ofFun fun r => r.basis = basis l

variable (l) in
/-- Owning the focus, with a non-empty point. -/
def ownNE : Assertion (relResource σ) :=
  ConvolutionAlgebra.ofFun fun r => r.basis = basis l ∧ ∃ s t, r.point s t

/-- An atomic step: permission to do anything, behaviour within `Q`. -/
def stepA (Q : Endorel σ) : Assertion (relResource σ) :=
  ConvolutionAlgebra.ofFun fun r => r.basis.carrier = Set.univ ∧ ∀ s t, r.point s t → Q s t

/-! ### Liberation -/

variable (l) in
/-- Liberating the focus: remove a focus-part, and put back an arbitrary one. -/
def lib (R : Assertion (relResource σ)) : Assertion (relResource σ) :=
  ownNE l * (ownNE l -⊛ R)

/-- Soundness: every behaviour of the liberated assertion is in `H ; Q ; H`. -/
theorem sound {Q : Endorel σ} {z : relResource σ}
    (hz : lib l (stepA Q) z) {s t : σ} (hst : z.point s t) :
    libRel l Q s t := by
  obtain ⟨y, r, hyr, rfl, hy, hr⟩ := (Assertion.mul_apply _ _ _).mp hz
  obtain ⟨y', hy'r, ⟨hy'b, s₀, t₀, h₀⟩, hstep, hQ⟩ := (Assertion.sept_apply _ _ _).mp hr
  have hy : y.basis = basis l := hy.1
  -- the remainder ignores the focus
  have hrI : Ignores l r.point := by
    refine ignores_of_mem_polar_basis ?_
    have := SymmRel.subset_polar_comm.mp hyr r.point_mem_basis
    rwa [hy] at this
  obtain ⟨m, hym, hrm⟩ := hst
  -- the outer focus-part leaves the rest alone
  have hsm : havoc l s m := havoc_of_mem_basis (hy ▸ y.point_mem_basis) hym
  -- the inner focus-part, being non-empty, ties `(m, t)` to a pair of `Q`
  have hy'B : y'.point ∈ (basis l).carrier := hy'b ▸ y'.point_mem_basis
  have hQ' : Q (l.set m (l.get s₀)) (l.set t (l.get t₀)) :=
    hQ _ _ ⟨_, basis_move hy'B h₀ m, hrI.set _ hrm⟩
  exact ⟨_, ⟨_, havoc_trans hsm (havoc_set m _), hQ'⟩, havoc_set' t _⟩

/-- Completeness: every pair of `H ; Q ; H` is a behaviour of the liberated assertion. -/
theorem complete {Q : Endorel σ} {s t : σ} (h : libRel l Q s t) :
    ∃ z, lib l (stepA Q) z ∧ z.point s t := by
  obtain ⟨w, ⟨u, hsu, hQ⟩, hwt⟩ := h
  -- the remainder: move the rest from `u`'s to `w`'s, keeping the focus
  let q : Endorel σ := fun p p' =>
    l.set p (l.get u) = u ∧ l.set p' (l.get w) = w ∧ l.get p' = l.get p
  have hqI : Ignores l q := by
    refine ⟨fun h => h.2.2, fun {p p'} b h => ⟨?_, ?_, ?_⟩⟩
    · rw [l.set_set]; exact h.1
    · rw [l.set_set]; exact h.2.1
    · rw [l.get_set, l.get_set]
  have hqB : q ∈ (restBasis l).carrier := by
    rw [restBasis_carrier]
    exact mem_polar_basis_of_ignores hqI
  let r : relResource σ := ⟨(q, restBasis l), hqB⟩
  let y' : relResource σ := ⟨(move l (l.get u) (l.get w), basis l), move_mem_basis _ _⟩
  let y : relResource σ := ⟨(havoc l, basis l), havoc_mem_basis⟩
  have hD : ∀ x : relResource σ, x.basis = basis l → x ## r := fun x hx => by
    rw [relResource.D_def, hx]
    exact basis_D_restBasis
  refine ⟨partial_semigroup.mul y r, (Assertion.mul_apply _ _ _).mpr
    ⟨y, r, hD y rfl, rfl, ⟨rfl, s, s, havoc_refl s⟩, ?_⟩, ?_⟩
  · refine (Assertion.sept_apply _ _ _).mpr ⟨y', hD y' rfl, ⟨rfl, u, l.set u (l.get w), ?_⟩, ?_, ?_⟩
    · exact ⟨l.get w, ⟨rfl, rfl⟩, rfl⟩
    · exact basis_mul_polar
    · rintro p p' ⟨m, ⟨b, ⟨hpu, rfl⟩, rfl⟩, hm, hp', hget⟩
      have hp : p = u := by
        rw [l.set_set] at hm
        rw [← hm, ← hpu, l.set_get]
      have hp'w : p' = w := by
        have hg : l.get p' = l.get w := by rw [hget, l.get_set]
        calc p' = l.set p' (l.get p') := (l.set_get p').symm
          _ = w := by rw [hg]; exact hp'
      rw [hp, hp'w]
      exact hQ
  · -- `s` to `t`: havoc the focus to that of `t`, then move the rest
    refine ⟨l.set s (l.get t), havoc_set s _, ?_, ?_, ?_⟩
    · show l.set (l.set s (l.get t)) (l.get u) = u
      rw [l.set_set]
      exact hsu.symm
    · show l.set t (l.get w) = w
      have : t = l.set w (l.get t) := hwt
      conv_lhs => rw [this]
      rw [l.set_set, l.set_get]
    · rw [l.get_set]

/-- Liberation by septraction computes the relational liberation of Meinicke and Hayes. -/
theorem lib_points (Q : Endorel σ) (s t : σ) :
    (∃ z, lib l (stepA Q) z ∧ z.point s t) ↔ libRel l Q s t :=
  ⟨fun ⟨_, hz, hst⟩ => sound hz hst, complete⟩

/-! ### Precision and idempotence -/

/-- The remainder after a non-empty focus-part is determined by the merge. -/
theorem rem_le {p p' r r' : Endorel σ} (hp : p ∈ (basis l).carrier)
    (hp' : p' ∈ (basis l).carrier) (hne : ∃ s t, p s t) (hr : Ignores l r)
    (hr' : Ignores l r') (h : comp p r = comp p' r') {u w : σ} (huw : r u w) : r' u w := by
  obtain ⟨s₀, t₀, h₀⟩ := hne
  have hc : comp p r (l.set u (l.get s₀)) (l.set w (l.get t₀)) :=
    ⟨_, basis_move hp h₀ u, hr.set _ huw⟩
  rw [h] at hc
  obtain ⟨m, hpm, hrm⟩ := hc
  have hm : m = l.set u (l.get m) := by
    have := havoc_of_mem_basis hp' hpm
    unfold havoc at this
    rwa [l.set_set] at this
  have hgm : l.get m = l.get t₀ := by rw [← hr'.get_eq hrm, l.get_set]
  have := hr'.set (l.get u) hrm
  rw [hm, hgm, l.set_set, l.set_get, l.set_set, ← hr.get_eq huw, l.set_get] at this
  exact this

variable (l) in
/-- Owning the focus with a non-empty point is precise. -/
instance ownNE_precise : Precise (ownNE l) := by
  refine Assertion.precise_iff.mpr fun y r y' r' hyr hyr' he hy hy' => ?_
  obtain ⟨hyb, hne⟩ := hy
  obtain ⟨hyb', hne'⟩ := hy'
  have hS : r.basis.carrier ⊆ (relCommuteRel σ).polar (basis l).carrier := by
    have := SymmRel.subset_polar_comm.mp hyr
    rwa [hyb] at this
  have hS' : r'.basis.carrier ⊆ (relCommuteRel σ).polar (basis l).carrier := by
    have := SymmRel.subset_polar_comm.mp hyr'
    rwa [hyb'] at this
  have hI := ignores_of_mem_polar_basis (hS r.point_mem_basis)
  have hI' := ignores_of_mem_polar_basis (hS' r'.point_mem_basis)
  have hpt : comp y.point r.point = comp y'.point r'.point := congrArg relResource.point he
  have hB := hyb ▸ y.point_mem_basis
  have hB' := hyb' ▸ y'.point_mem_basis
  ext1
  · funext u w
    exact propext ⟨fun h => rem_le hB hB' hne hI hI' hpt h,
      fun h => rem_le hB' hB hne' hI' hI hpt.symm h⟩
  · have hb : partial_semigroup.mul y.basis r.basis = partial_semigroup.mul y'.basis r'.basis :=
      congrArg relResource.basis he
    rw [hyb, hyb'] at hb
    exact frame_cancel hS hS' hb


/-! ### The constrainer reading: resources as cylinders

The *mover* reading of a resource (the guarantee `⋃ basis`) says its steps change only its own
part. The *constrainer* reading says it constrains only its own part, and anything else may
happen in the same step: the point followed by any relation commuting with the basis,

    cyl r = point r ; ⋃ basis′.

At a single step, weak conjunction of two resources taking the same step is intersection, and
separating conjunction maps to it (`cyl_mul_le_left`, `cyl_mul_le_right`, `cyl_inf_le`), so a
joint step is the intersection of what each resource says about its part. Liberation is then
septraction alone, with nothing put back (`lib_cyl`). -/

section Cylinders

variable {σ : Type}

/-- The largest relation in a closed set: the union of its members. -/
def topRel (S : ClosedSet (relCommuteRel σ)) : Endorel σ := fun a b => ∃ q ∈ S.carrier, q a b

/-- The commutant of a closed set, as a closed set. -/
def complBasis (S : ClosedSet (relCommuteRel σ)) : ClosedSet (relCommuteRel σ) :=
  ClosedSet.closure ((relCommuteRel σ).polar S.carrier)

theorem complBasis_carrier (S : ClosedSet (relCommuteRel σ)) :
    (complBasis S).carrier = (relCommuteRel σ).polar S.carrier := by
  rw [complBasis, ClosedSet.closure_carrier, SymmRel.polar_polar_polar]

theorem topRel_comp {S : ClosedSet (relCommuteRel σ)} {a b : σ}
    (h : comp (topRel S) (topRel S) a b) : topRel S a b := by
  obtain ⟨m, ⟨q₁, h₁, e₁⟩, ⟨q₂, h₂, e₂⟩⟩ := h
  exact ⟨comp q₁ q₂, relResource.comp_mem S h₁ h₂, m, e₁, e₂⟩

theorem topRel_id (S : ClosedSet (relCommuteRel σ)) (a : σ) : topRel S a a :=
  ⟨idRel, relResource.idRel_mem S, rfl⟩

/-- The constrainer reading of a resource, at a single step. -/
def cyl (r : relResource σ) : Endorel σ := comp r.point (topRel (complBasis r.basis))

/-- Separating conjunction maps into intersection: the merge says at least what each part
says. -/
theorem cyl_mul_le_left {y z : relResource σ} (h : y ## z) {s t : σ}
    (hst : cyl (partial_semigroup.mul y z) s t) : cyl y s t := by
  obtain ⟨m, ⟨k, hyk, hzk⟩, hT⟩ := hst
  have hz : z.point ∈ (complBasis y.basis).carrier := by
    rw [complBasis_carrier]
    exact SymmRel.subset_polar_comm.mp h z.point_mem_basis
  have hsub : (complBasis (partial_semigroup.mul y z).basis).carrier ⊆
      (complBasis y.basis).carrier := by
    rw [complBasis_carrier, complBasis_carrier]
    exact SymmRel.polar_anti fun _ hq => SymmRel.subset_polar_polar _ (Or.inl hq)
  obtain ⟨q, hq, hqm⟩ := hT
  exact ⟨k, hyk, topRel_comp ⟨m, ⟨_, hz, hzk⟩, ⟨q, hsub hq, hqm⟩⟩⟩

theorem cyl_mul_le_right {y z : relResource σ} (h : y ## z) {s t : σ}
    (hst : cyl (partial_semigroup.mul y z) s t) : cyl z s t := by
  rw [commutative_partial_semigroup.mul_commutative h] at hst
  exact cyl_mul_le_left (ClosedSet.D_comm.mp h) hst

end Cylinders

variable {σ a : Type} {l : LawfulLens σ a}

theorem complBasis_basis : (complBasis (basis l)).carrier = (restBasis l).carrier := by
  rw [complBasis_carrier, restBasis_carrier]

theorem complBasis_restBasis : (complBasis (restBasis l)).carrier = (basis l).carrier := by
  rw [complBasis_carrier, restBasis_carrier, (basis l).closed]

/-- For the focus and the rest, intersection maps back: what the two parts say about the same
step is exactly the merged step. -/
theorem cyl_inf_le {y r : relResource σ} (hy : y.basis = basis l) (hr : r.basis = restBasis l)
    {s t : σ} (h₁ : cyl y s t) (h₂ : cyl r s t) : cyl (partial_semigroup.mul y r) s t := by
  obtain ⟨m₁, hym, q₁, hq₁, hq₁m⟩ := h₁
  obtain ⟨m₂, hrm, q₂, hq₂, hq₂m⟩ := h₂
  rw [hy, complBasis_basis, restBasis_carrier] at hq₁
  rw [hr, complBasis_restBasis] at hq₂
  have hget : l.get t = l.get m₁ := (ignores_of_mem_polar_basis hq₁).get_eq hq₁m
  have hsm : m₁ = l.set s (l.get m₁) := havoc_of_mem_basis (hy ▸ y.point_mem_basis) hym
  have hmt : t = l.set m₂ (l.get t) := havoc_of_mem_basis hq₂ hq₂m
  have hrI : Ignores l r.point := by
    refine ignores_of_mem_polar_basis ?_
    have := r.point_mem_basis
    rwa [hr, restBasis_carrier] at this
  have hr' := hrI.set (l.get t) hrm
  rw [hget, ← hsm, ← hget, ← hmt] at hr'
  exact ⟨t, ⟨m₁, hym, hr'⟩, topRel_id _ t⟩

variable (l) in
/-- Owning the focus with the havoc point. -/
def havocRes : relResource σ := ⟨(havoc l, basis l), havoc_mem_basis⟩

/-- A remainder of a full step after removing a focus-part owns exactly the rest. -/
theorem rem_basis {Q : Endorel σ} {r : relResource σ} (hr : (ownNE l -⊛ stepA Q) r) :
    r.basis = restBasis l := by
  obtain ⟨y, hyr, ⟨hyb, -⟩, hfull, -⟩ := (Assertion.sept_apply _ _ _).mp hr
  have hS : r.basis.carrier ⊆ (relCommuteRel σ).polar (basis l).carrier := by
    have := SymmRel.subset_polar_comm.mp hyr
    rwa [hyb] at this
  have hT : (restBasis l).carrier ⊆ (relCommuteRel σ).polar (basis l).carrier := by
    rw [restBasis_carrier]
  refine frame_cancel hS hT (ClosedSet.ext ?_)
  have : (partial_semigroup.mul y.basis r.basis).carrier = Set.univ := hfull
  rw [hyb] at this
  rw [this, basis_mul_polar]

/-- Liberation in the constrainer reading is septraction alone: the remainder, read as a
cylinder, is the liberated step. -/
theorem lib_cyl (Q : Endorel σ) (s t : σ) :
    (∃ r, (ownNE l -⊛ stepA Q) r ∧ cyl r s t) ↔ libRel l Q s t := by
  constructor
  · rintro ⟨r, hr, m, hrm, q, hq, hqm⟩
    have hrb := rem_basis hr
    rw [hrb, complBasis_restBasis] at hq
    have hmt : havoc l m t := havoc_of_mem_basis hq hqm
    have hD : havocRes l ## r := by
      rw [relResource.D_def, hrb]
      exact basis_D_restBasis
    have hz : lib l (stepA Q) (partial_semigroup.mul (havocRes l) r) :=
      (Assertion.mul_apply _ _ _).mpr ⟨_, r, hD, rfl, ⟨rfl, s, s, havoc_refl s⟩, hr⟩
    obtain ⟨w, hQ, hwm⟩ := sound hz ⟨s, havoc_refl s, hrm⟩
    exact ⟨w, hQ, havoc_trans hwm hmt⟩
  · intro h
    obtain ⟨z, hz, hst⟩ := complete h
    obtain ⟨y, r, hyr, rfl, ⟨hyb, -⟩, hr⟩ := (Assertion.mul_apply _ _ _).mp hz
    obtain ⟨m, hym, hrm⟩ := hst
    have hsm : m = l.set s (l.get m) := havoc_of_mem_basis (hyb ▸ y.point_mem_basis) hym
    have hS : r.basis.carrier ⊆ (relCommuteRel σ).polar (basis l).carrier := by
      have := SymmRel.subset_polar_comm.mp hyr
      rwa [hyb] at this
    have hrI : Ignores l r.point := ignores_of_mem_polar_basis (hS r.point_mem_basis)
    have hr' := hrI.set (l.get s) hrm
    rw [hsm, l.set_set, l.set_get] at hr'
    have hH : havoc l ∈ (complBasis r.basis).carrier := by
      rw [complBasis_carrier]
      have := SymmRel.polar_anti (R := relCommuteRel σ) hS
      rw [(basis l).closed] at this
      exact this havoc_mem_basis
    exact ⟨r, hr, _, hr', havoc l, hH, havoc_set' t _⟩

end SepAlg.RelLens

namespace SepAlg

/-- For a precise `P`, removing and replacing `P` is idempotent: cancellation gives one
direction, reverse modus ponens the other. -/
theorem Assertion.sep_sept_idem {ρ : Type} [partial_semigroup ρ] {P : Assertion ρ} [Precise P]
    (R : Assertion ρ) : P * (P -⊛ (P * (P -⊛ R))) = P * (P -⊛ R) :=
  le_antisymm (mult_isol sept_sep_le) (le_sep_sept (mult_isol le_top))

namespace RelLens

variable {σ a : Type} (l : Optics.LawfulLens σ a)

/-- Liberation is idempotent. -/
theorem lib_lib (R : Assertion (relResource σ)) : lib l (lib l R) = lib l R :=
  Assertion.sep_sept_idem R

/-- Liberation is normal. -/
theorem lib_bot : lib l (⊥ : Assertion (relResource σ)) = ⊥ := by
  ext z
  constructor
  · intro hz
    obtain ⟨_, r, -, -, -, hr⟩ := (Assertion.mul_apply _ _ _).mp hz
    obtain ⟨_, -, -, h⟩ := (Assertion.sept_apply _ _ _).mp hr
    exact h
  · exact False.elim

end RelLens

end SepAlg

/-! ### The universal dual

Meinicke and Hayes liberate a rely by the universal dual, `E_x(rely r) = rely(A_x r)` with
`A_x = ¬ E_x ¬`. At a single step, `A_x Q` relates `s` to `t` when every variant of `s` and
`t` in the focus is related by `Q`. It is computed by the other adjunction, the wand:
`ownNE l ∗ (ownNE l -∗ R)` keeps the resources whose every focus-variant is in `R`
(`all_points`). -/

namespace SepAlg.RelLens

open Optics Endorel

variable {σ a : Type} {l : LawfulLens σ a}

theorem havoc_symm {s u : σ} (h : havoc l s u) : havoc l u s := by
  unfold havoc at *
  conv_lhs => rw [← l.set_get s]
  rw [h, l.set_set, l.set_get]

theorem set_of_havoc {s u : σ} (h : havoc l s u) (c : a) : l.set u c = l.set s c := by
  rw [h, l.set_set]

variable (l) in
/-- The universal dual of liberation, on relations: every focus-variant is related. -/
def allRel (Q : Endorel σ) : Endorel σ := fun s t => ∀ u w, havoc l s u → havoc l t w → Q u w

theorem allRel_iff {Q : Endorel σ} {s t : σ} :
    allRel l Q s t ↔ ¬ libRel l (fun a b => ¬ Q a b) s t := by
  constructor
  · rintro h ⟨w, ⟨u, hsu, hnq⟩, hwt⟩
    exact hnq (h u w hsu (havoc_symm hwt))
  · intro h u w hsu htw
    by_contra hq
    exact h ⟨w, ⟨u, hsu, hq⟩, havoc_symm htw⟩

variable (l) in
/-- Keeping what survives every focus-part: remove a focus-part with the wand, put one back. -/
def libAll (R : Assertion (relResource σ)) : Assertion (relResource σ) :=
  ownNE l * (ownNE l ⊸ R)

theorem all_sound {Q : Endorel σ} {z : relResource σ} (hz : libAll l (stepA Q) z) {s t : σ}
    (hst : z.point s t) : allRel l Q s t := by
  obtain ⟨y, r, hyr, rfl, ⟨hyb, -⟩, hr⟩ := (Assertion.mul_apply _ _ _).mp hz
  have hS : r.basis.carrier ⊆ (relCommuteRel σ).polar (basis l).carrier := by
    have := SymmRel.subset_polar_comm.mp hyr
    rwa [hyb] at this
  have hrI := ignores_of_mem_polar_basis (hS r.point_mem_basis)
  have hD : havocRes l ## r := by
    have := hyr
    rw [relResource.D_def, hyb] at this
    exact this
  obtain ⟨-, hQ⟩ := (Assertion.wand_apply _ _ _).mp hr (havocRes l) hD
    ⟨rfl, s, s, havoc_refl s⟩
  obtain ⟨m, hym, hrm⟩ := hst
  have hsm : havoc l s m := havoc_of_mem_basis (hyb ▸ y.point_mem_basis) hym
  intro u w hsu htw
  refine hQ u w ⟨l.set m (l.get w), ?_, ?_⟩
  · show l.set m (l.get w) = l.set u (l.get (l.set m (l.get w)))
    rw [l.get_set, set_of_havoc hsm, set_of_havoc hsu]
  · have := hrI.set (l.get w) hrm
    rwa [← htw] at this

theorem all_complete {Q : Endorel σ} {s t : σ} (h : allRel l Q s t) :
    ∃ z, libAll l (stepA Q) z ∧ z.point s t := by
  let q : Endorel σ := fun u w => l.get w = l.get u ∧ allRel l Q u w
  have hqI : Ignores l q := by
    refine ⟨fun h => h.1, fun {u w} b h => ⟨by rw [l.get_set, l.get_set], ?_⟩⟩
    intro u' w' hu hw
    exact h.2 u' w' (havoc_trans (havoc_set u b) hu) (havoc_trans (havoc_set w b) hw)
  have hqB : q ∈ (restBasis l).carrier := by
    rw [restBasis_carrier]
    exact mem_polar_basis_of_ignores hqI
  let r : relResource σ := ⟨(q, restBasis l), hqB⟩
  have hD : ∀ x : relResource σ, x.basis = basis l → x ## r := fun x hx => by
    rw [relResource.D_def, hx]
    exact basis_D_restBasis
  refine ⟨partial_semigroup.mul (havocRes l) r, (Assertion.mul_apply _ _ _).mpr
    ⟨havocRes l, r, hD _ rfl, rfl, ⟨rfl, s, s, havoc_refl s⟩, ?_⟩, ?_⟩
  · refine (Assertion.wand_apply _ _ _).mpr fun y' hy'r hy' => ⟨?_, ?_⟩
    · show (partial_semigroup.mul y'.basis r.basis).carrier = Set.univ
      rw [hy'.1]
      exact basis_mul_polar
    · rintro p p' ⟨m, hy'm, -, hq⟩
      have hpm : havoc l p m := havoc_of_mem_basis (hy'.1 ▸ y'.point_mem_basis) hy'm
      exact hq p p' (havoc_symm hpm) (havoc_refl p')
  · refine ⟨l.set s (l.get t), havoc_set s _, ?_, ?_⟩
    · show l.get t = l.get (l.set s (l.get t))
      rw [l.get_set]
    · intro u w hu hw
      exact h u w (havoc_trans (havoc_set s _) hu) hw

/-- The wand form computes the universal dual of liberation. -/
theorem all_points (Q : Endorel σ) (s t : σ) :
    (∃ z, libAll l (stepA Q) z ∧ z.point s t) ↔ allRel l Q s t :=
  ⟨fun ⟨_, hz, hst⟩ => all_sound hz hst, all_complete⟩

end SepAlg.RelLens
