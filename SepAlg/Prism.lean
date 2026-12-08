import SepAlg.LensLogic
import Optics.Prism

/-!
# Ownership through prisms

A well-formed prism is a setter (`prismSetter`): its update applies a function to the contents
when the value is in the prism's shape, and does nothing otherwise (`pOver`). So the one
points-to (`SepAlg.LensLogic`) is taken through it, or through a lens followed by it
(`Setter.comp`), with the same rules: the update rule `triple_over`, compatibility
`mapsTo_D_iff`, satisfiability `pt_sep_satisfiable`. What such a points-to says is weaker
than a lens's: if the value is in the prism's shape, its contents are `v` (`embed_pt_prism`).

Points-to through prisms separate alternatives rather than locations: two of them are
compatible when their updates commute, as those through the two cases of a sum do, an update of
one case being a no-op in the other. Their separating conjunction then owns one value per case,
a product, over a state holding only one of them; updating each in turn needs no test of which
case holds, and the postcondition resolves it.

## Main results

* `prismSetter` : a well-formed prism as a setter.
* `embed_pt_prism`, `embed_pt_lens_prism` : "if the value is in the prism's shape, its
  contents are `v`".
* `basis_comp_subset` : owning the contents through a prism is weaker than owning the part.
-/

namespace SepAlg

open Optics LensRes PointedResource closedResource

variable {σ A B : Type}

/-- Update through a prism: apply `g` to the payload if the prism matches, and leave the value
unchanged otherwise. -/
def pOver (p : Prism A B) (g : B → B) (a : A) : A :=
  match p.matchS a with
  | .inl b => p.build (g b)
  | .inr a' => a'

theorem pOver_comp {p : Prism A B} (hp : p.WellFormed) (f g : B → B) :
    pOver p f ∘ pOver p g = pOver p (f ∘ g) := by
  funext a
  simp only [Function.comp_apply]
  unfold pOver
  cases h : p.matchS a with
  | inl b => simp only [hp.1 (g b), Function.comp_apply]
  | inr a' =>
    obtain rfl := hp.2.2 a a' h
    simp only [h]

/-- A well-formed prism as a setter. -/
def prismSetter {p : Prism A B} (hp : p.WellFormed) : Setter A B :=
  ⟨pOver p, pOver_comp hp⟩

@[simp] theorem prismSetter_over {p : Prism A B} (hp : p.WellFormed) (g : B → B) :
    (prismSetter hp).over g = pOver p g := rfl

/-- Setting the contents through a prism leaves alone a value whose contents, if present, are
already `v`. -/
theorem pOver_const_eq_iff {p : Prism A B} (hp : p.WellFormed) (v : B) (a : A) :
    pOver p (fun _ => v) a = a ↔ ∀ b, p.preview a = some b → b = v := by
  unfold pOver
  cases h : p.matchS a with
  | inl c =>
    simp only [Prism.preview, h, Option.some.injEq, forall_eq']
    constructor
    · intro he
      have := congrArg p.matchS he
      rw [hp.1 v, h] at this
      exact (Sum.inl.inj this).symm
    · rintro rfl
      exact hp.2.1 a c h
  | inr a' =>
    obtain rfl := hp.2.2 a a' h
    simp [Prism.preview, h]

/-- A points-to through a prism describes the values whose contents, if in the prism's shape,
are `v`. -/
theorem embed_pt_prism {p : Prism A B} (hp : p.WellFormed) (v : B) :
    (embed (prismSetter hp ↦ₐ v) : Set A) = {a | ∀ b, p.preview a = some b → b = v} := by
  rw [embed_pt_setTo]
  ext a
  exact pOver_const_eq_iff hp v a

/-- A points-to through a lens and then a prism describes the states where, if the focused
part is in the prism's shape, its contents are `v`. -/
theorem embed_pt_lens_prism {p : Prism A B} (hp : p.WellFormed) (l : LawfulLens σ A) (v : B) :
    (embed ((toSetter l).comp (prismSetter hp) ↦ₐ v) : Set σ) =
      {s | ∀ b, p.preview (l.get s) = some b → b = v} := by
  rw [embed_pt_setTo]
  ext s
  change l.set s (pOver p (fun _ => v) (l.get s)) = s ↔
    ∀ b, p.preview (l.get s) = some b → b = v
  rw [← pOver_const_eq_iff hp v]
  constructor
  · intro h
    have := congrArg l.get h
    rwa [l.get_set] at this
  · intro h
    rw [h, l.set_get]

/-- The polar of a closure is the polar of its generating set. -/
theorem polar_closure {M : Type} {R : SymmRel M} (S : Set M) :
    R.polar (ClosedSet.closure S : ClosedSet R).carrier = R.polar S :=
  SymmRel.polar_polar_polar S

/-- Owning the inner focus of a composite is weaker than owning the outer one: through a lens
and then a prism, weaker than through the lens. -/
theorem basis_comp_subset {C : Type} (S : Setter σ A) (T : Setter A C) :
    (basis (S.comp T)).carrier ⊆ (basis S).carrier :=
  SymmRel.polar_anti (SymmRel.polar_anti (by rintro _ ⟨g, rfl⟩; exact ⟨T.over g, rfl⟩))

end SepAlg
