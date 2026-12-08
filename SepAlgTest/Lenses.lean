import SepAlg.Lens

/-!
# Test: points-to resources for the fields of a record

The two projection lenses of `A × B` are independent, so `fst ↦ v` and `snd ↦ w` are
compatible, and together they describe exactly the single state `(v, w)`. Two points-to
resources on the same field are incompatible.
-/

namespace SepAlgTest.Lenses

open SepAlg SepAlg.LensRes PointedResource

variable {A B : Type}

/-- The lens onto the first field. -/
def fstL : Optics.LawfulLens (A × B) A where
  get := Prod.fst
  set p v := (v, p.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The lens onto the second field. -/
def sndL : Optics.LawfulLens (A × B) B where
  get := Prod.snd
  set p w := (p.1, w)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

theorem fst_snd_independent : Independent (fstL : Optics.LawfulLens (A × B) A) sndL :=
  fun _ _ _ => rfl

example (v : A) (w : B) : (fstL ↦ v) ## (sndL ↦ w) :=
  (mapsTo_D_iff _ _ v w).mpr fst_snd_independent

/-- `fst ↦ v * snd ↦ w` describes exactly the state `(v, w)`. -/
example (v : A) (w : B) :
    states (partial_semigroup.mul (fstL ↦ v) (sndL ↦ w)) = {(v, w)} := by
  rw [states_mapsTo_mul fst_snd_independent]
  ext ⟨x, y⟩
  simp [fstL, sndL]

/-- Two points-to resources on the same field are incompatible (when the field has two
distinct values). -/
example (v v' : A) (hv : v ≠ v') (w : B) :
    ¬ ((fstL : Optics.LawfulLens (A × B) A) ↦ v) ## (fstL ↦ v') := by
  rw [mapsTo_D_iff]
  intro h
  have := congrArg Prod.fst (h (fun _ => v) (fun _ => v') (v, w))
  exact hv (by simpa [Optics.Lens.over, fstL] using this)

end SepAlgTest.Lenses
