import SepAlg.Resource
import SepAlg.ClosedResource
import SepAlg.Convolution

/-!
# Embedding resource assertions as state assertions

Programs run on states `α`, while separation-logic assertions live over resources. This file
maps an assertion over resources, `P : Assertion ρ`, to a set of states `⟦P⟧ : Set α`, using the
*image reading*: a resource with point `f` describes the states in the range of `f`, and

`⟦P⟧ = {a | ∃ r, P r ∧ a ∈ range (point r)}`.

The construction only needs each resource's set of states, with merging shrinking it and units
describing every state (`StateResource`). The usual source is a point `ρ → (α → α)` that is `id`
on units, and that commutes and composes when compatible resources merge (`PointedResource`),
with the states of a resource the range of its point. Both `resource α` and `closedResource α`
are instances. Relational resources (`SepAlg.RelResource`) give states as the range of a
relation.

## Main results

* `embed_gc` : `embed` is a left adjoint (to `pull`), so it is monotone and preserves all joins
  (`embed_mono`, `embed_sSup`, `embed_bot`).
* `embed_mul_subset` : `⟦P * R⟧ ⊆ ⟦P⟧ ∩ ⟦R⟧`. A separated assertion implies each of its parts
  about the actual state. The reverse inclusion fails in general (see the discussion of the
  image reading: `range (succ ∘ succ) ⊊ range succ ∩ range succ`).
* `embed_one` : `⟦emp⟧` is every state.
-/

namespace SepAlg

/-- A partial monoid of resources each describing a set of states `α`: merging compatible
resources describes fewer states, and units describe every state. -/
class StateResource (ρ : Type) (α : outParam Type) [partial_semigroup ρ]
    [partial_monoid ρ] where
  /-- The states a resource describes. -/
  states : ρ → Set α
  states_mul_subset {r s : ρ} : r ## s →
    states (partial_semigroup.mul r s) ⊆ states r ∩ states s
  states_unit {e : ρ} : e ∈ partial_monoid.E → states e = Set.univ

/-- A partial monoid of resources whose elements act on states `α` through a point. -/
class PointedResource (ρ : Type) (α : outParam Type) [partial_semigroup ρ]
    [partial_monoid ρ] where
  /-- The point of a resource: the function describing the current state. -/
  point : ρ → α → α
  point_mul {r s : ρ} : r ## s → point (partial_semigroup.mul r s) = point r ∘ point s
  point_unit {e : ρ} : e ∈ partial_monoid.E → point e = id
  commute_of_D {r s : ρ} : r ## s → Function.Commute (point r) (point s)

namespace PointedResource

variable {ρ α : Type} [partial_semigroup ρ] [partial_monoid ρ]

/-- The states of a pointed resource: the range of its point. -/
instance (priority := 100) toStateResource [PointedResource ρ α] : StateResource ρ α where
  states r := Set.range (point r)
  states_mul_subset {r s} h := by
    rintro _ ⟨b, rfl⟩
    rw [point_mul h]
    exact ⟨⟨_, rfl⟩, ⟨point r b, (commute_of_D h b).symm⟩⟩
  states_unit he := by
    rw [point_unit he]
    exact Set.range_id

/-- The states a single resource describes. -/
abbrev states [StateResource ρ α] (r : ρ) : Set α := StateResource.states r

theorem states_eq_range [PointedResource ρ α] (r : ρ) : states r = Set.range (point r) := rfl

variable [StateResource ρ α]

/-- Embed an assertion over resources as an assertion over states. -/
def embed (P : Assertion ρ) : Set α := {a | ∃ r, P r ∧ a ∈ states r}

/-- The right adjoint of `embed`: the resources all of whose states lie in `X`. -/
def pull (X : Set α) : Assertion ρ := ConvolutionAlgebra.ofFun fun r => states r ⊆ X

theorem mem_embed {P : Assertion ρ} {a : α} : a ∈ embed P ↔ ∃ r, P r ∧ a ∈ states r :=
  Iff.rfl

theorem embed_gc : GaloisConnection (embed : Assertion ρ → Set α) pull := by
  intro P X
  constructor
  · intro h r hr _ ha
    exact h ⟨r, hr, ha⟩
  · rintro h a ⟨r, hr, ha⟩
    exact h r hr ha

@[gcongr] theorem embed_mono : Monotone (embed : Assertion ρ → Set α) := embed_gc.monotone_l

theorem embed_sSup (S : Set (Assertion ρ)) :
    (embed (sSup S) : Set α) = ⋃ P ∈ S, embed P := by
  rw [embed_gc.l_sSup]
  rfl

@[simp] theorem embed_bot : (embed (⊥ : Assertion ρ) : Set α) = ∅ := embed_gc.l_bot

/-- Separating conjunction embeds into conjunction. -/
theorem embed_mul_subset (P R : Assertion ρ) :
    (embed (P * R) : Set α) ⊆ embed P ∩ embed R := by
  rintro a ⟨t, hPR, ha⟩
  obtain ⟨y, z, hyz, rfl, hy, hz⟩ := (Assertion.mul_apply P R _).mp hPR
  have := StateResource.states_mul_subset hyz ha
  exact ⟨⟨y, hy, this.1⟩, ⟨z, hz, this.2⟩⟩

/-- The unit assertion `emp` embeds as every state. -/
theorem embed_one [Nonempty ρ] : (embed (1 : Assertion ρ) : Set α) = Set.univ := by
  refine Set.eq_univ_of_forall fun a => ?_
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨e, he, -⟩ := partial_monoid.unit_existL (x := r)
  refine ⟨e, ?_, by rw [states, StateResource.states_unit he]; trivial⟩
  rw [ConvolutionAlgebra.one_apply, iSup_Prop_eq]
  exact ⟨he, trivial⟩

end PointedResource

/-! ### Instances -/

instance {α : Type} : Inhabited (resource α) := ⟨empty⟩

instance {α : Type} : Inhabited (closedResource α) := ⟨closedResource.empty⟩

instance {α : Type} : PointedResource (resource α) α where
  point := point
  point_mul _ := point_merge
  point_unit he := by
    rw [Set.mem_singleton_iff.mp he]
    rfl
  commute_of_D h := congrFun (h _ point_in_basis _ point_in_basis)

instance {α : Type} : PointedResource (closedResource α) α where
  point := closedResource.point
  point_mul _ := rfl
  point_unit he := by
    rw [Set.mem_singleton_iff.mp he]
    rfl
  commute_of_D {r s} h := (h r.point_mem_basis s.point_mem_basis).symm

end SepAlg
