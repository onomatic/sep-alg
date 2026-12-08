import SepAlg.LensLogic
import SepAlg.Tactic

/-!
# Worked example: two independent field updates

The state is a record of two natural numbers. The program sets the first field to `1` and then
the second to `2`. We verify it compositionally:

1. each update is specified on its own field alone (`triple_set`);
2. each specification is extended to the whole record, either with the frame rule
   (`prog_spec`), or in the wand style by proving an entailment, by hand
   (`prog_spec_wand`) or with `sep_solve` (`prog_spec_auto`);
3. the two are composed with the sequencing rule.

At no point is the other field mentioned in a local specification, and no resource algebra
was defined for the record: the footprints come from the lenses.
Finally, `Triple.sound` turns the derived triple into a statement about actual runs.
-/

namespace SepAlgTest.TwoFields

open SepAlg SepAlg.LensRes Optics PointedResource

/-- The state: a record with two fields. -/
abbrev St := ℕ × ℕ

/-- The lens onto the first field. -/
def xL : LawfulLens St ℕ where
  get := Prod.fst
  set p v := (v, p.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The lens onto the second field. -/
def yL : LawfulLens St ℕ where
  get := Prod.snd
  set p w := (p.1, w)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

theorem xy_independent : Independent xL yL := fun _ _ _ => rfl

/-- The program: `x := 1; y := 2`. -/
def prog : St → St := setTo yL 2 ∘ setTo xL 1

/-- The specification, derived with the frame and sequencing rules only. -/
theorem prog_spec :
    Triple ((xL ↦ₐ 0) * (yL ↦ₐ 0)) prog ((xL ↦ₐ 1) * (yL ↦ₐ 2)) :=
  -- `x := 1`, framing `y ↦ 0` on the right
  ((triple_set xL 0 1).frame (F := yL ↦ₐ 0)).seq
  -- `y := 2`, framing `x ↦ 1` on the left
    ((triple_set yL 0 2).frame_left (F := xL ↦ₐ 1))

/-- The same specification in the wand style: each local triple is applied in the larger
context, with no frame chosen. The side entailments are closed by cancelling common factors
and the wand adjunction, here by hand. -/
theorem prog_spec_wand :
    Triple ((xL ↦ₐ 0) * (yL ↦ₐ 0)) prog ((xL ↦ₐ 1) * (yL ↦ₐ 2)) :=
  -- `x := 1`: cancel `x ↦ 0`, then `y ↦ 0 ⊢ x ↦ 1 -∗ x ↦ 1 ∗ y ↦ 0`
  ((triple_set xL 0 1).apply (R := (xL ↦ₐ 1) * (yL ↦ₐ 0))
      (sep_mono_right (le_wand_sep _ _))).seq
  -- `y := 2`: rearrange, cancel `y ↦ 0`, then `x ↦ 1 ⊢ y ↦ 2 -∗ x ↦ 1 ∗ y ↦ 2`
    ((triple_set yL 0 2).apply (by
      rw [sep_comm (xL ↦ₐ 1)]
      exact sep_mono_right (wand_intro (sep_comm _ _).le)))

/-- The same again, with the side entailments closed automatically by `sep_solve`. -/
theorem prog_spec_auto :
    Triple ((xL ↦ₐ 0) * (yL ↦ₐ 0)) prog ((xL ↦ₐ 1) * (yL ↦ₐ 2)) :=
  ((triple_set xL 0 1).apply (R := (xL ↦ₐ 1) * (yL ↦ₐ 0)) (by sep_solve)).seq
    ((triple_set yL 0 2).apply (by sep_solve))

/-- Directed cancellation with a side condition: the `x` factors differ syntactically, so the
pattern pairs them up and leaves their entailment as a goal. -/
example : (xL ↦ₐ (0 + 1)) * (yL ↦ₐ 2) ≤ (yL ↦ₐ 2) * (xL ↦ₐ 1) := by
  sep_cancel [(?_ : xL ↦ₐ _ ≤ xL ↦ₐ _), le_refl (yL ↦ₐ 2)]
  rfl

/-- A lemma with a hypothesis as a hint: it is a rule, applied to every pair it matches, and the
equations between the matched values become the side goals. -/
example : (xL ↦ₐ (0 + 1)) * (yL ↦ₐ 2) ≤ (yL ↦ₐ (1 + 1)) * (xL ↦ₐ 1) := by
  sep_cancel [pt_le_of_eq]
  · show 0 + 1 = 1
    rfl
  · show 2 = 1 + 1
    rfl

/-- The precondition is satisfiable. -/
theorem pre_satisfiable :
    ((xL ↦ₐ 0) * (yL ↦ₐ 0)) (partial_semigroup.mul (xL ↦ 0).1 (yL ↦ 0).1) :=
  pt_sep_satisfiable xy_independent 0 0

/-- On actual states: from any state described by the precondition, the program ends with
`x = 1` and `y = 2`. -/
theorem prog_correct {s : St} (hs : s ∈ embed ((xL ↦ₐ 0) * (yL ↦ₐ 0))) :
    (prog s).1 = 1 ∧ (prog s).2 = 2 := by
  have h := embed_mul_subset _ _ (prog_spec.sound hs)
  rw [embed_pt, embed_pt] at h
  exact ⟨h.1, h.2⟩

/-- The same reasoning reorders freely: the separating conjunction is commutative. -/
example :
    Triple ((yL ↦ₐ 0) * (xL ↦ₐ 0)) prog ((yL ↦ₐ 2) * (xL ↦ₐ 1)) := by
  rw [sep_comm (yL ↦ₐ 0), sep_comm (yL ↦ₐ 2)]
  exact prog_spec

/-! ### Genericity

Nothing above depended on the record: for every state type `α`, assertions over its closed
resources are a commutative unital quantale, found by instance search alone. -/

example (α : Type) : IsQuantale (Assertion (closedResource α)) := inferInstance

example (α : Type) : CommSemigroup (Assertion (closedResource α)) := inferInstance

example (α : Type) : Monoid (Assertion (closedResource α)) := inferInstance

end SepAlgTest.TwoFields
