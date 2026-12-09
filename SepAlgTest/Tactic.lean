import SepAlg.Tactic

/-!
# Test: entailment tactics

`ac_cancel` removes common factors up to associativity and commutativity, for any monotone
operator, optionally directed by entailments with pattern holes, and `residuate` uses a
residuation adjunction. On assertions they are available as `sep_cancel` and `sep_wand`, and
`sep_solve` alternates them, over any commutative partial monoid of resources.
-/

namespace SepAlgTest.Tactic

open SepAlg

variable {ρ : Type} [partial_semigroup ρ] [partial_monoid ρ] [commutative_partial_semigroup ρ]
variable (A B C D : Assertion ρ)

/-- Cancellation leaves the residual entailment. -/
example (h : B ≤ D) : A * B * C ≤ C * (D * A) := by
  sep_cancel
  exact h

example : A * (B * C) ≤ C * A * B := by sep_solve

example : A ≤ A * 1 := by sep_solve

/-- The side entailments produced by `Triple.apply`. -/
example : A * B ≤ A * (C -∗ C * B) := by sep_solve

example : A * B ≤ B * (C -∗ A * C) := by sep_solve

/-- Nested wands. -/
example : B ≤ (A -∗ (C -∗ A * B * C)) := by sep_solve

/-- Directed cancellation: only the given pair is cancelled, and `?_` becomes a side goal. -/
example (h : A ≤ C) : A * B ≤ C * B := by
  sep_cancel [(?_ : A ≤ C)]
  · exact le_rfl
  · exact h

/-- Patterns: `_` is solved by matching against the factors. -/
example (f : ℕ → Assertion ρ) (h : f 1 ≤ f 2) : f 1 * B ≤ B * f 2 := by
  sep_cancel [(?_ : f _ ≤ f _), le_refl B]
  exact h

/-- `le_refl` as a rule cancels every syntactically common factor, like plain `sep_cancel`. -/
example (h : B ≤ D) : A * B * C ≤ C * D * A := by
  sep_cancel [le_refl]
  exact h

/-- The generic `ac_cancel` works for other monotone operators, here `⊔` and `⊓` in a lattice. -/
example {L : Type} [Lattice L] (a b c d : L) (h : b ≤ d) : a ⊔ b ⊔ c ≤ c ⊔ (d ⊔ a) := by
  ac_cancel [le_refl a, le_refl c, h]

example {L : Type} [Lattice L] (a b c : L) (h : b ≤ c) : a ⊓ b ≤ c ⊓ a := by
  ac_cancel
  exact h

/-- And for `+` on ordered additive structures. -/
example {M : Type} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] (x y z : M)
    (h : y ≤ z) : x + y ≤ z + x := by
  ac_cancel
  exact h

/-- `sep_wand` uses the residuation adjunction: here the magic wand. -/
example (h : C * A ≤ B) : A ≤ (C -∗ B) := by
  sep_wand
  exact h

/-- The generic `residuate` for Heyting implication. -/
example {H : Type} [HeytingAlgebra H] (a b c : H) : a ⊓ b ≤ c → b ≤ a ⇨ c := by
  intro h
  residuate
  exact h

/-- And together with `ac_cancel` in a Heyting algebra. -/
example {H : Type} [HeytingAlgebra H] (a b c : H) (h : b ≤ c) : b ≤ a ⇨ (c ⊓ a) := by
  residuate
  ac_cancel
  exact h

/-- `res_mp` for Heyting implication: modus ponens in context. -/
example {H : Type} [HeytingAlgebra H] (a b c d : H) (h : b ⊓ c ≤ d) : c ⊓ (a ⇨ b) ⊓ a ≤ d := by
  res_mp
  exact h

/-- What the premise needs and the rest does not give is left as a goal. -/
example {H : Type} [HeytingAlgebra H] (a b c : H) (h : c ≤ a) : c ⊓ (a ⇨ b) ≤ b := by
  res_mp
  -- `c ≤ a ⊓ (b ⇨ b)`
  exact le_inf h (by simp)

/-- A side whose conjuncts all cancel is left with `⊤`, the unit of `⊓`. -/
example {H : Type} [HeytingAlgebra H] (a b : H) : a ⊓ b ≤ b := by
  ac_cancel
  -- `a ≤ ⊤`
  exact le_top

/-- With units, `sep_auto` works in any Heyting algebra: modus ponens and a frame. -/
example {H : Type} [HeytingAlgebra H] (a b c : H) : a ⊓ c ⊓ (a ⇨ b) ≤ b ⊓ c := by sep_auto

/-- `res_mp` for the residual of a quantale, here the magic wand. -/
example (h : B * C ≤ D) : C * (A -∗ B) * A ≤ D := by
  res_mp
  exact h

/-- Resources are not duplicated: `sep_solve` does not close `A ∗ B ⊢ A ∗ A ∗ B`. -/
example : A * B ≤ A * B := by
  fail_if_success (have : A * B ≤ A * A * B := by sep_solve)
  sep_solve

end SepAlgTest.Tactic
