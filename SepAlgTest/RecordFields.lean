import SepAlg.ClosedResource

/-!
# Test: splitting a record into its fields

For a record `A × B`, let `fieldX` be every function that changes only the first field, and
`fieldY` every function that changes only the second. We check that, with closed bases:

* each field footprint is the commutant of the other (`polar_fieldX`, `polar_fieldY`),
* so both are closed (`closedX`, `closedY`),
* the two are compatible (`X_D_Y`),
* and their join is every function on the record (`X_mul_Y`), including ones such as the
  swap of the two fields that are not built field by field.

Finally we instantiate this at `ℤ × ℤ`.
-/

namespace SepAlgTest.RecordFields

open SepAlg SymmRel

variable {A B : Type}

/-- Functions that change only the first field. -/
def fieldX : Set (A × B → A × B) := {F | ∃ g : A → A, F = fun p => (g p.1, p.2)}

/-- Functions that change only the second field. -/
def fieldY : Set (A × B → A × B) := {F | ∃ h : B → B, F = fun p => (p.1, h p.2)}

theorem polar_fieldX [Nonempty A] : (commuteRel (A × B)).polar fieldX = fieldY := by
  ext F
  constructor
  · intro hF
    -- Commuting with the constant maps on the first field pins `F` down.
    have hc : ∀ (c : A) (p : A × B), F (c, p.2) = (c, (F p).2) := fun c p =>
      (hF ⟨fun _ => c, rfl⟩ p).symm
    obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨fun y => (F (a, y)).2, funext fun p => hc p.1 (a, p.2)⟩
  · rintro ⟨h, rfl⟩ _ ⟨g, rfl⟩ p
    rfl

theorem polar_fieldY [Nonempty B] : (commuteRel (A × B)).polar fieldY = fieldX := by
  ext F
  constructor
  · intro hF
    have hc : ∀ (c : B) (p : A × B), F (p.1, c) = ((F p).1, c) := fun c p =>
      (hF ⟨fun _ => c, rfl⟩ p).symm
    obtain ⟨b⟩ := ‹Nonempty B›
    exact ⟨fun x => (F (x, b)).1, funext fun p => hc p.2 (p.1, b)⟩
  · rintro ⟨g, rfl⟩ _ ⟨h, rfl⟩ p
    rfl

variable [Nonempty A] [Nonempty B]

theorem closedX : (commuteRel (A × B)).polar ((commuteRel (A × B)).polar fieldX) = fieldX := by
  rw [polar_fieldX, polar_fieldY]

theorem closedY : (commuteRel (A × B)).polar ((commuteRel (A × B)).polar fieldY) = fieldY := by
  rw [polar_fieldY, polar_fieldX]

/-- The footprint of the first field, as a closed set. -/
def Sx : ClosedSet (commuteRel (A × B)) := ⟨fieldX, closedX⟩

/-- The footprint of the second field, as a closed set. -/
def Sy : ClosedSet (commuteRel (A × B)) := ⟨fieldY, closedY⟩

/-- The two field footprints are compatible. -/
theorem X_D_Y : (Sx : ClosedSet (commuteRel (A × B))) ## Sy := by
  rw [ClosedSet.D_def]
  change fieldX ⊆ (commuteRel (A × B)).polar fieldY
  rw [polar_fieldY]

omit [Nonempty A] [Nonempty B] in
/-- The only function changing neither field is the identity. -/
theorem fieldX_inter_fieldY : (fieldX : Set (A × B → A × B)) ∩ fieldY = {id} := by
  ext F
  constructor
  · rintro ⟨⟨g, rfl⟩, ⟨h, hh⟩⟩
    funext p
    have := congrFun hh p
    simp only [Prod.ext_iff] at this
    exact Prod.ext this.1 rfl
  · rintro rfl
    exact ⟨⟨id, rfl⟩, ⟨id, rfl⟩⟩

/-- Joining the two field footprints gives every function on the record. -/
theorem X_mul_Y :
    (partial_semigroup.mul (Sx : ClosedSet (commuteRel (A × B))) Sy).carrier = Set.univ := by
  rw [ClosedSet.mul_carrier]
  change (commuteRel (A × B)).polar ((commuteRel (A × B)).polar (fieldX ∪ fieldY)) = _
  rw [polar_union, polar_fieldX, polar_fieldY, Set.inter_comm, fieldX_inter_fieldY]
  exact Set.eq_univ_of_forall fun F _ hid => by
    rw [Set.mem_singleton_iff.mp hid]
    exact fun _ => rfl

/-- In particular the swap of the two fields is in the join, though it is not built field by
field. -/
example : (fun p : A × A => (p.2, p.1)) ∈
    (partial_semigroup.mul (Sx : ClosedSet (commuteRel (A × A))) Sy).carrier := by
  rw [X_mul_Y]
  trivial

/-! ### The concrete record `ℤ × ℤ` -/

example : (Sx : ClosedSet (commuteRel (ℤ × ℤ))) ## Sy := X_D_Y

example : (partial_semigroup.mul (Sx : ClosedSet (commuteRel (ℤ × ℤ))) Sy).carrier =
    Set.univ := X_mul_Y

end SepAlgTest.RecordFields
