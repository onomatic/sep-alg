import SepAlg.Ghost
import SepAlg.Tactic

/-!
# Test: a ghost counter

The physical state is a record `ℕ × ℕ` with fields `x` and `y`. The program increments `x`.
We add a ghost field counting increments: the augmented state is `(ℕ × ℕ) × ℕ`, with the
physical part reached through the lens `π` and the ghost counter through `gL`.

1. On the augmented state, the step "increment `x` and the ghost counter" is specified in the
   usual way, from the lens rules, the frame rule and `sep_solve`.
2. That step implements the physical increment (`Refines`).
3. Erasing the ghost gives a statement about the physical program alone.
-/

namespace SepAlgTest.Ghost

open SepAlg SepAlg.LensRes Optics PointedResource

/-- Physical states. -/
abbrev Phys := ℕ × ℕ

/-- Augmented states: physical state and a ghost counter. -/
abbrev Aug := Phys × ℕ

/-- The physical part of the augmented state. -/
def π : LawfulLens Aug Phys where
  get := Prod.fst
  set s p := (p, s.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The ghost counter. -/
def gL : LawfulLens Aug ℕ where
  get := Prod.snd
  set s k := (s.1, k)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The physical field `x`. -/
def xL : LawfulLens Phys ℕ where
  get := Prod.fst
  set p v := (v, p.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The physical field `x`, seen from the augmented state. -/
def xG : LawfulLens Aug ℕ := lensComp π xL

theorem xG_gL_independent : Independent xG gL := fun _ _ _ => rfl

/-- The physical program: `x := x + 1`. -/
def inc : Phys → Phys := xL.over (· + 1)

/-- The augmented step: increment `x`, and count the increment in the ghost. -/
def inc' : Aug → Aug := gL.over (· + 1) ∘ xG.over (· + 1)

/-- The augmented step, specified with ghost state. -/
theorem inc'_spec (n k : ℕ) :
    Triple ((xG ↦ₐ n) * (gL ↦ₐ k)) inc' ((xG ↦ₐ (n + 1)) * (gL ↦ₐ (k + 1))) :=
  ((triple_over xG (· + 1) n).apply (R := (xG ↦ₐ (n + 1)) * (gL ↦ₐ k)) (by sep_solve)).seq
    ((triple_over gL (· + 1) k).apply (by sep_solve))

/-- The augmented step implements the physical increment: the ghost update is invisible. -/
theorem inc'_refines : Refines π inc' inc :=
  (refines_over π inc).comp (refines_ghost (π := π) rfl)

/-- Every physical state with `x = n` is the image of an augmented precondition state. -/
theorem pre_covers (n y k : ℕ) :
    (n, y) ∈ π.get '' embed ((xG ↦ₐ n) * (gL ↦ₐ k)) := by
  refine ⟨((n, y), k), ⟨_, pt_sep_satisfiable xG_gL_independent n k, ((n, y), k), rfl⟩, rfl⟩

/-- Erasing the ghost: the physical program increments `x`. -/
theorem inc_correct (n y : ℕ) : (inc (n, y)).1 = n + 1 := by
  obtain ⟨t, ht, hst⟩ := (inc'_spec n 0).erase inc'_refines (pre_covers n y 0)
  have h := embed_mul_subset _ _ ht
  rw [embed_pt, embed_pt] at h
  rw [← hst]
  exact h.1

end SepAlgTest.Ghost
