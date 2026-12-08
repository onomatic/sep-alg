import SepAlg.Logic
import SepAlg.Lens

/-!
# Points-to assertions and their proof rules

For any setter `o` (a lens, a prism, anything with an `over`: `SepAlg.ToSetter`), the
points-to assertion `o ↦ₐ v` holds of exactly the points-to resource `o ↦ v` (from
`SepAlg.Lens`), viewed as a `closedResource σ`. No resource algebra is chosen for the state: the
footprint of `o ↦ₐ v` is the closure of the setter's updates, and compatibility of two points-to
assertions is independence of their setters. The rules hold for every setter; what a points-to
says of the state depends on the setter (`embed_pt` for lenses, `embed_pt_setTo` in general).

## Main results

* `triple_set` : `{o ↦ₐ v} setTo o w {o ↦ₐ w}`.
* `triple_over` : `{o ↦ₐ v} over g {o ↦ₐ g v}`.
* `embed_pt` : for a lens, `l ↦ₐ v` describes exactly the states with `l.get s = v`.
* `pt_sep_satisfiable` : for independent setters, `o ↦ₐ v * o' ↦ₐ w` holds of some resource.
-/

namespace SepAlg

open Optics LensRes PointedResource closedResource

variable {σ a b : Type} {O O' : Type} [ToSetter O σ a] [ToSetter O' σ b]

/-- The points-to assertion: holds exactly of the points-to resource. -/
def pt (o : O) (v : a) : Assertion (closedResource σ) :=
  ConvolutionAlgebra.ofFun fun r => r = (o ↦ v).1

/-- The points-to assertion `o ↦ₐ v`: `o` is elaborated first, so `v` at its focus type. -/
scoped syntax:60 (name := ptStx) term:61 " ↦ₐ " term:61 : term

open Lean Elab Term in
@[term_elab ptStx] def elabPt : TermElab := fun stx expected? => do
  let `($o ↦ₐ $v) := stx | throwUnsupportedSyntax
  elabThroughSetter ``pt o v expected?

@[app_unexpander pt] meta def unexpandPt : Lean.PrettyPrinter.Unexpander
  | `($_ $o $v) => `($o ↦ₐ $v)
  | _ => throw ()

theorem pt_apply (o : O) (v : a) (r : closedResource σ) :
    (o ↦ₐ v) r ↔ r = (o ↦ v).1 := Iff.rfl

/-- Points-to assertions with equal values entail each other; useful as a `sep_cancel` hint,
leaving the equation as a side goal. -/
theorem pt_le_of_eq {o : O} {v v' : a} (h : v = v') : (o ↦ₐ v) ≤ (o ↦ₐ v') :=
  h ▸ le_rfl

/-- Updating the focus. -/
theorem triple_over (o : O) (g : a → a) (v : a) :
    Triple (o ↦ₐ v) ((toSetter o).over g) (o ↦ₐ g v) := by
  rintro r rfl
  refine ⟨over_mem_basis o g, ?_⟩
  exact closedResource.ext (over_setTo o g v) rfl

/-- Setting the focus. -/
theorem triple_set (o : O) (v w : a) :
    Triple (o ↦ₐ v) (setTo o w) (o ↦ₐ w) :=
  triple_over o (fun _ => w) v

/-- `o ↦ₐ v` describes the states of the points-to resource. -/
theorem embed_pt_eq_states (o : O) (v : a) : (embed (o ↦ₐ v) : Set σ) = states (o ↦ v) := by
  ext s
  constructor
  · rintro ⟨r, rfl, hs⟩
    exact hs
  · intro hs
    exact ⟨_, rfl, hs⟩

/-- `o ↦ₐ v` describes the states where setting the focus to `v` changes nothing. -/
theorem embed_pt_setTo (o : O) (v : a) :
    (embed (o ↦ₐ v) : Set σ) = {s | setTo o v s = s} := by
  rw [embed_pt_eq_states, states_mapsTo_setTo]

/-- `l ↦ₐ v` describes exactly the states whose focus is `v`. -/
theorem embed_pt (l : LawfulLens σ a) (v : a) :
    (embed (l ↦ₐ v) : Set σ) = {s | l.get s = v} := by
  rw [embed_pt_eq_states, states_mapsTo]

/-- Points-to assertions through independent setters can be separated. -/
theorem pt_sep_satisfiable {o : O} {o' : O'} (h : Independent o o') (v : a) (w : b) :
    ((o ↦ₐ v) * (o' ↦ₐ w)) (partial_semigroup.mul (o ↦ v).1 (o' ↦ w).1) :=
  (Assertion.mul_apply _ _ _).mpr ⟨_, _, (mapsTo_D_iff o o' v w).mpr h, rfl, rfl, rfl⟩

end SepAlg
