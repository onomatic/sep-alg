import SepAlg.Prism

/-!
# Test: ownership through prisms

A lens followed by a prism focuses on "the contents of this part, if it is in the right
shape". For a record with an optional field `x : Option T`, the field lens followed by the
`some` prism gives "the value of `x`, if it exists", a setter (`xS`). The points-to through
it, `xS ↦ v`, is the one points-to of every setter:

* its point updates the contents to `v` when present, and does nothing otherwise;
* its basis is the closure of all such updates.

We check, for the record `Option T × Option U`:

* `x? ↦ v` describes the states where *if* `x` exists, it is `v` (`states_x`);
* `x? ↦ v` and `y? ↦ w` are compatible, and together describe "if `x` exists it is `v`, and if
  `y` exists it is `w`", with no explicit case split (`states_x_mul_y`);
* deleting `x` is compatible with owning its contents (`delete_compatible`), but creating
  `x` is not (`create_incompatible`);
* owning the contents is weaker than owning the whole field through the lens
  (`SepAlg.basis_comp_subset`).

The generic part (`pOver`, `prismSetter`, `embed_pt_lens_prism`) is in `SepAlg.Prism`.
-/

namespace SepAlgTest.Prisms

open SepAlg SepAlg.LensRes PointedResource Optics


/-! ### A record with two optional fields -/

variable {T U : Type}

/-- The prism onto the contents of an option. -/
def someP (T : Type) : Prism (Option T) T where
  matchS
    | some t => .inl t
    | none => .inr none
  build := some

theorem someP_wf : (someP T).WellFormed := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · rintro (_ | t) a h
    · cases h
    · cases h
      rfl
  · rintro (_ | t) s' h
    · cases h
      rfl
    · cases h

/-- The lens onto the first field. -/
def xL : LawfulLens (Option T × Option U) (Option T) where
  get := Prod.fst
  set p v := (v, p.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The lens onto the second field. -/
def yL : LawfulLens (Option T × Option U) (Option U) where
  get := Prod.snd
  set p w := (p.1, w)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The contents of `x`, if it exists. -/
def xS : Setter (Option T × Option U) T := (toSetter xL).comp (prismSetter someP_wf)

/-- The contents of `y`, if it exists. -/
def yS : Setter (Option T × Option U) U := (toSetter yL).comp (prismSetter someP_wf)

/-- `x? ↦ v`: "if `x` exists, it is `v`". -/
def xRes (v : T) : idemResource (Option T × Option U) := xS ↦ v

/-- `y? ↦ w`: "if `y` exists, it is `w`". -/
def yRes (w : U) : idemResource (Option T × Option U) := yS ↦ w

theorem states_x (v : T) :
    states (xRes (U := U) v) = {s | ∀ b, s.1 = some b → b = v} := by
  rw [xRes, ← embed_pt_eq_states, xS, embed_pt_lens_prism]
  ext ⟨_ | t, y⟩ <;> simp [xL, someP, Prism.preview]

theorem states_y (w : U) :
    states (yRes (T := T) w) = {s | ∀ b, s.2 = some b → b = w} := by
  rw [yRes, ← embed_pt_eq_states, yS, embed_pt_lens_prism]
  ext ⟨x, _ | u⟩ <;> simp [yL, someP, Prism.preview]

/-- The two conditional resources are compatible. -/
theorem x_D_y (v : T) (w : U) : xRes v ## yRes w := by
  refine (mapsTo_D_iff xS yS v w).mpr fun g h s => ?_
  rfl

/-- Together they say: if `x` exists it is `v`, and if `y` exists it is `w`. -/
theorem states_x_mul_y (v : T) (w : U) :
    states (partial_semigroup.mul (xRes v) (yRes w)) =
      {s | (∀ b, s.1 = some b → b = v) ∧ (∀ b, s.2 = some b → b = w)} := by
  rw [idemResource.states_mul (x_D_y v w), states_x, states_y]
  rfl

/-- Deleting `x`. -/
def deleteX : Option T × Option U → Option T × Option U := fun s => (none, s.2)

/-- Creating `x` with value `c`. -/
def createX (c : T) : Option T × Option U → Option T × Option U := fun s => (some c, s.2)

/-- Deleting `x` commutes with every update of its contents, so it is compatible with owning
the contents. -/
theorem delete_compatible (v : T) :
    deleteX ∈ (commuteRel _).polar (xRes (U := U) v).basis.carrier := by
  change deleteX ∈ (commuteRel _).polar (basis xS).carrier
  rw [LensRes.basis, polar_closure]
  rintro _ ⟨g, rfl⟩ s
  rfl

/-- Creating `x` does not commute with updating its contents, so it is incompatible with
owning them. -/
theorem create_incompatible (v c : T) (hvc : v ≠ c) :
    createX c ∉ (commuteRel (Option T × Option U)).polar (xRes (U := U) v).basis.carrier := by
  change createX c ∉ (commuteRel _).polar (basis xS).carrier
  rw [LensRes.basis, polar_closure]
  intro h
  obtain ⟨u⟩ : Nonempty (Option U) := ⟨none⟩
  have := congrArg Prod.fst (h ⟨fun _ => v, rfl⟩ (none, u))
  change (some v : Option T) = some c at this
  exact hvc (Option.some.inj this)

end SepAlgTest.Prisms
