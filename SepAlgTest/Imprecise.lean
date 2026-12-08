import SepAlg.Ghost
import SepAlg.Septraction
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Test: points-to is not precise in `closedResource`

With closed bases of *functions*, merging a frame with a points-to cell can forget part of the
frame's basis. On states `Fin 2 × Fin 3`, with `fstL` the lens onto the first component:

* the frames compatible with `fstL ↦ v` act only on the second component, as maps `k` of
  `Fin 3` (`cmap k`);
* the closures of `G = {cmap k | k 0 = 0}` and of `G' = {cmap k | k 0 = 0, k 1 ≠ 0, k 2 ≠ 0}`
  are different (`S_ne_S'`): the map `mix`, which changes the first component depending on
  whether the second is `0`, commutes with `G'` but not with `G`;
* but they have the same join with the cell's basis (`join_eq`): `mix` does not commute with the
  cell's footprint, and among maps that do, `G` and `G'` have the same commutant.

So `(fstL ↦ v) ∗ (S, id) = (fstL ↦ v) ∗ (S', id)` with `S ≠ S'`, and `fstL ↦ₐ v` is not precise
(`not_precise`). Compare `SepAlg.RelLens.precise_pt`: with relations, points-to is precise.
-/

namespace SepAlgTest.Imprecise

open SepAlg Optics LensRes

/-- Two fields: the first of two values, the second of three. -/
abbrev St := Fin 2 × Fin 3

/-- The lens onto the first component. -/
def fstL : LawfulLens St (Fin 2) where
  get := Prod.fst
  set s v := (v, s.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- A map of the second component, as a map of the state. -/
def cmap (k : Fin 3 → Fin 3) : St → St := fun s => (s.1, k s.2)

/-- Maps of the second component fixing `0`. -/
def G : Set (St → St) := {f | ∃ k : Fin 3 → Fin 3, k 0 = 0 ∧ f = cmap k}

/-- Those that also keep `1` and `2` away from `0`. -/
def G' : Set (St → St) := {f | ∃ k : Fin 3 → Fin 3, k 0 = 0 ∧ k 1 ≠ 0 ∧ k 2 ≠ 0 ∧ f = cmap k}

/-- Collapses the first component to `0` when the second is `0`, and the second to `0`. -/
def mix : St → St := fun s => if s.2 = 0 then (0, 0) else (s.1, 0)

/-- The maps commuting with the cell's footprint are exactly the maps of the second
component. -/
theorem eq_cmap_of_mem_polar {f : St → St} (hf : f ∈ (commuteRel St).polar (footprint fstL)) :
    f = cmap fun c => (f (0, c)).2 := by
  obtain ⟨-, hset⟩ := mem_polar_footprint_iff.mp hf
  funext s
  have h := hset (0, s.2) s.1
  change f (s.1, s.2) = (s.1, (f (0, s.2)).2) at h
  exact h

theorem cmap_commute {k k' : Fin 3 → Fin 3} :
    Function.Commute (cmap k) (cmap k') ↔ Function.Commute k k' := by
  constructor
  · intro h c
    exact congrArg Prod.snd (h (0, c))
  · intro h s
    exact Prod.ext rfl (h s.2)

theorem cmap_mem_polar (k : Fin 3 → Fin 3) : cmap k ∈ (commuteRel St).polar (footprint fstL) :=
  mem_polar_footprint_iff.mpr ⟨rfl, fun _ _ => rfl⟩

/-- Among maps of the second component, `G` and `G'` have the same commutant. -/
theorem commutant_eq : ∀ k : Fin 3 → Fin 3,
    (∀ g : Fin 3 → Fin 3, g 0 = 0 → Function.Commute g k) ↔
      (∀ g : Fin 3 → Fin 3, g 0 = 0 → g 1 ≠ 0 → g 2 ≠ 0 → Function.Commute g k) := by
  unfold Function.Commute Function.Semiconj
  decide +kernel

theorem polar_footprint_union (H : Set (St → St)) (_hH : H ⊆ {f | ∃ k, f = cmap k}) :
    (commuteRel St).polar (footprint fstL ∪ H) =
      {f | ∃ k, f = cmap k ∧ ∀ h ∈ H, Function.Commute h f} := by
  ext f
  rw [SymmRel.polar_union]
  constructor
  · rintro ⟨hf, hH'⟩
    exact ⟨_, eq_cmap_of_mem_polar hf, fun h hh => SymmRel.mem_polar.mp hH' h hh⟩
  · rintro ⟨k, rfl, hk⟩
    exact ⟨cmap_mem_polar k, SymmRel.mem_polar.mpr hk⟩

/-- The two frames have the same join with the cell's basis. -/
theorem join_eq : (commuteRel St).polar (footprint fstL ∪ G) =
    (commuteRel St).polar (footprint fstL ∪ G') := by
  rw [polar_footprint_union G (fun _ ⟨k, _, hk⟩ => ⟨k, hk⟩),
    polar_footprint_union G' (fun _ ⟨k, _, _, _, hk⟩ => ⟨k, hk⟩)]
  ext f
  refine exists_congr fun k => and_congr_right fun hf => ?_
  subst hf
  have := commutant_eq k
  constructor
  · rintro hG _ ⟨g, h0, _, _, rfl⟩
    exact cmap_commute.mpr (this.mp (fun g' hg' => cmap_commute.mp (hG _ ⟨g', hg', rfl⟩))
      g h0 ‹_› ‹_›)
  · rintro hG' _ ⟨g, h0, rfl⟩
    exact cmap_commute.mpr (this.mpr (fun g' hg' h1 h2 =>
      cmap_commute.mp (hG' _ ⟨g', hg', h1, h2, rfl⟩)) g h0)

/-- The frames' bases. -/
def S : ClosedSet (commuteRel St) := ClosedSet.closure G
def S' : ClosedSet (commuteRel St) := ClosedSet.closure G'

theorem mix_mem_polar : mix ∈ (commuteRel St).polar G' := by
  refine SymmRel.mem_polar.mpr ?_
  rintro _ ⟨k, h0, h1, h2, rfl⟩
  change Function.Commute (cmap k) mix
  revert k
  unfold Function.Commute Function.Semiconj
  decide +kernel

theorem S_ne_S' : S ≠ S' := by
  intro h
  have hz : cmap (fun _ => 0) ∈ S'.carrier := by
    rw [← h]
    exact SymmRel.subset_polar_polar _ ⟨_, rfl, rfl⟩
  have := SymmRel.mem_polar.mp hz mix mix_mem_polar (1, 1)
  revert this
  decide +kernel

/-- The two frames, with the identity as point. -/
def r : closedResource St := ⟨(id, S), closedResource.id_mem S⟩
def r' : closedResource St := ⟨(id, S'), closedResource.id_mem S'⟩

theorem compat (H : Set (St → St)) (hH : H ⊆ {f | ∃ k, f = cmap k}) (T : ClosedSet (commuteRel St))
    (hT : T = ClosedSet.closure H) : (basis fstL) ## T := by
  rw [hT, ClosedSet.D_def, ClosedSet.closure_carrier, SymmRel.polar_polar_polar]
  intro f hf
  refine SymmRel.mem_polar.mpr fun h hh => ?_
  obtain ⟨k, rfl⟩ := hH hh
  have : basis fstL = ClosedSet.closure (footprint fstL) := rfl
  rw [this, ClosedSet.closure_carrier] at hf
  exact SymmRel.mem_polar.mp hf _ (cmap_mem_polar k)

theorem not_precise (v : Fin 2) : ¬ Precise (fstL ↦ₐ v) := by
  intro hP
  let R : Assertion (closedResource St) := ConvolutionAlgebra.ofFun fun x => x = r
  have hD : (fstL ↦ v).1 ## r := compat G (fun _ ⟨k, _, hk⟩ => ⟨k, hk⟩) S rfl
  have hD' : (fstL ↦ v).1 ## r' := compat G' (fun _ ⟨k, _, _, _, hk⟩ => ⟨k, hk⟩) S' rfl
  have hmul : partial_semigroup.mul (fstL ↦ v).1 r = partial_semigroup.mul (fstL ↦ v).1 r' := by
    ext1
    · rfl
    · show partial_semigroup.mul (basis fstL) S = partial_semigroup.mul (basis fstL) S'
      refine ClosedSet.ext ?_
      rw [ClosedSet.mul_carrier, ClosedSet.mul_carrier]
      show (commuteRel St).polar ((commuteRel St).polar
          ((ClosedSet.closure (footprint fstL)).carrier ∪ (ClosedSet.closure G).carrier)) =
        (commuteRel St).polar ((commuteRel St).polar
          ((ClosedSet.closure (footprint fstL)).carrier ∪ (ClosedSet.closure G').carrier))
      simp only [ClosedSet.closure_carrier, SymmRel.polar_union, SymmRel.polar_polar_polar]
      rw [← SymmRel.polar_union, ← SymmRel.polar_union, join_eq]
  have hx : ((fstL ↦ₐ v) * R) (partial_semigroup.mul (fstL ↦ v).1 r) :=
    (Assertion.mul_apply _ _ _).mpr ⟨_, _, hD, rfl, rfl, rfl⟩
  have hx' : ((fstL ↦ₐ v) * Rᶜ) (partial_semigroup.mul (fstL ↦ v).1 r) := by
    refine (Assertion.mul_apply _ _ _).mpr ⟨_, r', hD', hmul.symm, rfl, ?_⟩
    intro (h : r' = r)
    exact S_ne_S' (congrArg closedResource.basis h).symm
  have h := hP.sep_le_coimp R _ hx
  rw [Assertion.coimp_eq] at h
  exact h hx'

end SepAlgTest.Imprecise
