import SepAlg.LensLogic

/-!
# Ghost state

Ghost state is handled by working on a larger state `β` that contains the physical state `α`
through a lawful lens `π : LawfulLens β α`; the complement of the lens is the ghost. Nothing
else changes: resources, assertions, triples and tactics are generic in the state type, so they
apply to `β` directly. Physical locations are reached by composing their lenses with `π`
(`lensComp`), and ghost locations by lenses into the complement.

## Main results

* `Refines π c' c` : `c'` on `β` implements `c` on `α`, i.e. `π.get ∘ c' = c ∘ π.get`. A
  program may be implemented by itself (`refines_over`), by a pure ghost update
  (`refines_ghost`), or by a step that updates physical and ghost state together.
* `Triple.erase` : a triple proved on `β` for `c'` yields the corresponding statement about
  runs of `c` on physical states, by projecting along `π`.
* `mem_polar_footprint_iff` : the commutant of the physical footprint is exactly the ghost
  updates: those that never change the physical part and whose effect does not depend on it.
-/

namespace SepAlg

open Optics LensRes PointedResource

variable {α β γ : Type}

/-! ### Composing lenses -/

/-- Composition of lawful lenses, first `l` then `m`: `lean-optics`'s `Lens.comp` together
with its law-preservation theorem. -/
def lensComp (l : LawfulLens β α) (m : LawfulLens α γ) : LawfulLens β γ :=
  have h := Lens.comp_preserves_laws l.toLens m.toLens (Lens.lawful_wellFormed l)
    (Lens.lawful_wellFormed m)
  { toLens := l.toLens.comp m.toLens, get_set := h.1, set_get := h.2.1, set_set := h.2.2 }

/-- Updating through a composite lens is composition of the updates: `over` is functorial. -/
theorem over_lensComp (l : LawfulLens β α) (m : LawfulLens α γ) (g : γ → γ) :
    (lensComp l m).over g = l.over (m.over g) := rfl

/-! ### Refinement squares -/

/-- `c'` on the augmented state implements `c` on the physical state. -/
def Refines (π : LawfulLens β α) (c' : β → β) (c : α → α) : Prop :=
  π.get ∘ c' = c ∘ π.get

variable {π : LawfulLens β α}

/-- Running a physical program on the augmented state. -/
theorem refines_over (π : LawfulLens β α) (c : α → α) : Refines π (π.over c) c :=
  funext fun _ => π.get_set _ _

/-- A pure ghost update implements doing nothing. -/
theorem refines_ghost {g : β → β} (h : π.get ∘ g = π.get) : Refines π g id := h

theorem Refines.comp {c' d' : β → β} {c d : α → α} (h₁ : Refines π c' c)
    (h₂ : Refines π d' d) : Refines π (d' ∘ c') (d ∘ c) := by
  unfold Refines at *
  rw [← Function.comp_assoc, h₂, Function.comp_assoc, h₁, Function.comp_assoc]

/-- Erasing ghost state: a triple on the augmented state for `c'` gives the projected
statement about `c`. -/
theorem Triple.erase {P Q : Assertion (closedResource β)} {c' : β → β} {c : α → α}
    (h : Triple P c' Q) (hr : Refines π c' c) {s : α} (hs : s ∈ π.get '' embed P) :
    c s ∈ π.get '' embed Q := by
  obtain ⟨t, ht, rfl⟩ := hs
  exact ⟨c' t, h.sound ht, congrFun hr t⟩

/-! ### Ghost updates are the commutant of the physical footprint -/

/-- An update commutes with every physical update exactly when it never changes the physical
part and its effect does not depend on it. -/
theorem mem_polar_footprint_iff {g : β → β} :
    g ∈ (commuteRel β).polar (footprint π) ↔
      π.get ∘ g = π.get ∧ ∀ s v, g (π.set s v) = π.set (g s) v := by
  constructor
  · intro hg
    -- `g` commutes with every "set the physical part to `v`"
    have hset : ∀ s v, g (π.set s v) = π.set (g s) v := fun s v =>
      (hg ⟨fun _ => v, rfl⟩ s).symm
    refine ⟨funext fun s => ?_, hset⟩
    have := hset s (π.get s)
    rw [π.set_get] at this
    change π.get (g s) = π.get s
    conv_lhs => rw [this]
    exact π.get_set _ _
  · rintro ⟨hget, hset⟩ _ ⟨h, rfl⟩ s
    change π.set (g s) (h (π.get (g s))) = g (π.set s (h (π.get s)))
    rw [hset, show π.get (g s) = π.get s from congrFun hget s]

/-- Ghost updates implement doing nothing. -/
theorem refines_of_mem_polar {g : β → β} (hg : g ∈ (commuteRel β).polar (footprint π)) :
    Refines π g id :=
  refines_ghost (mem_polar_footprint_iff.mp hg).1

end SepAlg
