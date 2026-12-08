import SepAlg.IdempotentResource
import Optics.Lens

/-!
# Points-to resources

A points-to resource is taken through a *setter*: the updates of a focus, `over g` applying `g`
to it, composing as functions do (`Setter`). Lenses are setters (built on the `lean-optics`
library, fraware/lean-optics), and so are prisms and lenses followed by prisms
(`SepAlg.Prism`): anything with an `over` (`ToSetter`). From a setter `o` comes the points-to
resource `o ↦ v : idemResource σ`:

* its **point** sets the focus to `v`, `over (fun _ => v)`, idempotent since updates compose;
* its **basis** is the closure of the setter's footprint, `{over g | g : a → a}`: everything
  that changes only the focus.

One points-to serves every setter, and so do its laws: compatibility (`mapsTo_D_iff`),
idempotence, and the update rule (`SepAlg.LensLogic`). What a points-to says of the state is
what the setter's focus is: for a lens, `l.get s = v` (`states_mapsTo`); for a prism, the
contents equal `v` if the state is in its shape (`SepAlg.Prism`). In general, setting the focus
to `v` changes nothing (`states_mapsTo_setTo`).

## Main results

* `states_mapsTo` : for a lens, `l ↦ v` describes exactly the states with `l.get s = v`.
* `mapsTo_D_iff` : two points-to resources are compatible iff their setters are `Independent`,
  i.e. updates through one commute with updates through the other.
* `states_mapsTo_mul` : for independent lenses, `(l ↦ v) * (m ↦ w)` describes exactly the
  states with `l.get s = v ∧ m.get s = w`.
-/

namespace SepAlg

open Optics

/-! ### Setters -/

/-- A setter: the updates of a focus of the state, composing as functions do. -/
structure Setter (σ a : Type) where
  /-- Apply a function to the focus. -/
  over : (a → a) → σ → σ
  over_comp : ∀ f g, over f ∘ over g = over (f ∘ g)

/-- What a points-to can be taken through: lenses, prisms, setters. -/
class ToSetter (O : Type) (σ a : outParam Type) where
  /-- The setter. -/
  toSetter : O → Setter σ a

export ToSetter (toSetter)

instance {σ a : Type} : ToSetter (Setter σ a) σ a := ⟨id⟩

/-- A setter followed by another: updates of the inner focus. -/
def Setter.comp {σ a b : Type} (S : Setter σ a) (T : Setter a b) : Setter σ b where
  over f := S.over (T.over f)
  over_comp f g := by rw [S.over_comp, T.over_comp]

/-- A lawful lens as a setter. -/
@[reducible] def lensSetter {σ a : Type} (l : LawfulLens σ a) : Setter σ a where
  over := l.over
  over_comp f g := funext fun s => by
    simp only [Function.comp_apply, Lens.over]
    rw [l.get_set, l.set_set]

instance {σ a : Type} : ToSetter (LawfulLens σ a) σ a := ⟨lensSetter⟩

open Lean Elab Term Meta in
/-- Elaborate `f o v`, with `f` taking something with a setter and a value of its focus: `o`
first, then `v` at the focus type `o`'s setter determines, which an instance's output alone
would leave to `v`. -/
def elabThroughSetter (f : Name) (o v : Syntax) (expected? : Option Expr) : TermElabM Expr := do
  let oe ← elabTerm o none
  synthesizeSyntheticMVars (postpone := .yes)
  let oTy ← instantiateMVars (← inferType oe)
  let σ ← mkFreshExprMVar (mkSort levelOne)
  let a ← mkFreshExprMVar (mkSort levelOne)
  let a? ← try
      let _ ← synthInstance (mkApp3 (mkConst ``ToSetter) oTy σ a)
      pure (some (← instantiateMVars a))
    catch _ => pure none
  let os ← exprToSyntax oe
  match a? with
  | some a => elabTerm (← `($(mkIdent f) $os ($(⟨v⟩) : $(← exprToSyntax a)))) expected?
  | none => elabTerm (← `($(mkIdent f) $os $(⟨v⟩))) expected?

@[simp] theorem toSetter_lens_over {σ a : Type} (l : LawfulLens σ a) (g : a → a) :
    (toSetter l).over g = l.over g := rfl

/-! ### Footprints -/

namespace LensRes

variable {σ a b : Type} {O O' : Type} [ToSetter O σ a] [ToSetter O' σ b]

/-- The footprint: every function that changes only the focus. -/
def footprint (o : O) : Set (σ → σ) := Set.range (toSetter o).over

/-- Two setters are independent when updates through one commute with updates through the
other. -/
def Independent (o : O) (o' : O') : Prop :=
  ∀ g h, Function.Commute ((toSetter o).over g) ((toSetter o').over h)

theorem Independent.symm {o : O} {o' : O'} (h : Independent o o') : Independent o' o :=
  fun g g' => (h g' g).symm

/-- Setting the focus to a fixed value, as an endofunction of the state. -/
def setTo (o : O) (v : a) : σ → σ := (toSetter o).over fun _ => v

theorem setTo_eq_over (l : LawfulLens σ a) (v : a) : setTo l v = l.over fun _ => v := rfl

/-- For a lens, setting the focus. -/
theorem setTo_lens (l : LawfulLens σ a) (v : a) (s : σ) : setTo l v s = l.set s v := rfl

theorem setTo_lens_eq (l : LawfulLens σ a) (v : a) : setTo l v = fun s => l.set s v := rfl

/-- The closed footprint. -/
def basis (o : O) : ClosedSet (commuteRel σ) := ClosedSet.closure (footprint o)

theorem over_mem_basis (o : O) (g : a → a) : (toSetter o).over g ∈ (basis o).carrier :=
  SymmRel.subset_polar_polar _ ⟨g, rfl⟩

theorem setTo_mem_basis (o : O) (v : a) : setTo o v ∈ (basis o).carrier :=
  over_mem_basis o _

/-- Updating the focus after setting it sets it to the updated value. -/
theorem over_setTo (o : O) (g : a → a) (v : a) :
    (toSetter o).over g ∘ setTo o v = setTo o (g v) :=
  (toSetter o).over_comp _ _

theorem setTo_idem (o : O) (v : a) : setTo o v ∘ setTo o v = setTo o v :=
  over_setTo o _ v

/-! ### Points-to resources -/

/-- The points-to resource `o ↦ v`. -/
def mapsTo (o : O) (v : a) : idemResource σ :=
  ⟨⟨(setTo o v, basis o), setTo_mem_basis o v⟩, setTo_idem o v⟩

/-- The points-to resource `o ↦ v`. -/
scoped syntax:60 (name := mapsToStx) term:61 " ↦ " term:61 : term

open Lean Elab Term in
@[term_elab mapsToStx] def elabMapsTo : TermElab := fun stx expected? => do
  let `($o ↦ $v) := stx | throwUnsupportedSyntax
  elabThroughSetter ``mapsTo o v expected?

@[app_unexpander mapsTo] meta def unexpandMapsTo : Lean.PrettyPrinter.Unexpander
  | `($_ $o $v) => `($o ↦ $v)
  | _ => throw ()

@[simp] theorem point_mapsTo (o : O) (v : a) : (o ↦ v).point = setTo o v := rfl

@[simp] theorem basis_mapsTo (o : O) (v : a) : (o ↦ v).basis = basis o := rfl

open PointedResource in
/-- `o ↦ v` describes the states where setting the focus to `v` changes nothing. -/
theorem states_mapsTo_setTo (o : O) (v : a) : states (o ↦ v) = {s | setTo o v s = s} := by
  ext s
  constructor
  · rintro ⟨t, rfl⟩
    exact congrFun (setTo_idem o v) t
  · exact fun hs => ⟨s, hs⟩

open PointedResource in
/-- For a lens, `l ↦ v` describes exactly the states whose focused part is `v`. -/
theorem states_mapsTo (l : LawfulLens σ a) (v : a) :
    states (l ↦ v) = {s | l.get s = v} := by
  rw [states_mapsTo_setTo]
  ext s
  constructor
  · intro hs
    change l.set s v = s at hs
    change l.get s = v
    rw [← hs, l.get_set]
  · intro hs
    change l.set s v = s
    rw [← (show l.get s = v from hs), l.set_get]

/-- Points-to resources are compatible exactly when their setters are independent. -/
theorem mapsTo_D_iff (o : O) (o' : O') (v : a) (w : b) :
    (o ↦ v) ## (o' ↦ w) ↔ Independent o o' := by
  change ClosedSet.D (basis o) (basis o') ↔ _
  rw [basis, basis, ClosedSet.closure_D_closure_iff]
  constructor
  · intro h g k
    exact (h ⟨g, rfl⟩ ⟨k, rfl⟩).symm
  · rintro h _ ⟨g, rfl⟩ _ ⟨k, rfl⟩
    exact (h g k).symm

open PointedResource in
/-- For independent lenses, `(l ↦ v) * (m ↦ w)` describes exactly the states where both
parts have the given values. -/
theorem states_mapsTo_mul {l : LawfulLens σ a} {m : LawfulLens σ b} (h : Independent l m)
    (v : a) (w : b) :
    states (partial_semigroup.mul (l ↦ v) (m ↦ w)) = {s | l.get s = v ∧ m.get s = w} := by
  rw [idemResource.states_mul ((mapsTo_D_iff l m v w).mpr h), states_mapsTo, states_mapsTo]
  rfl

end LensRes

end SepAlg
