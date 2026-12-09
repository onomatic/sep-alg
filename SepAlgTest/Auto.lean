import SepAlg.Tactic

/-!
# Test: big conjunctions, pulling out, using wands, and search

Assertions form an ordered commutative monoid, so finite separating conjunctions are
`Finset.prod`, with Mathlib's lemmas and `gcongr`. `sep_pull` moves existentials, disjunctions
and pure facts from the left of an entailment into Lean, `sep_mp` uses a wand among the
resources, and `sep_auto` searches with these and the lattice laws.
-/

namespace SepAlgTest.Auto

open SepAlg

variable {ρ : Type} [partial_semigroup ρ] [partial_monoid ρ] [commutative_partial_semigroup ρ]
variable (A B C D : Assertion ρ) (P Q : ℕ → Assertion ρ)

/-! ### Finite separating conjunctions -/

/-- Monotonicity of a big conjunction, by `gcongr`. -/
example (s : Finset ℕ) (h : ∀ i ∈ s, P i ≤ Q i) : ∏ i ∈ s, P i ≤ ∏ i ∈ s, Q i := by
  gcongr with i hi
  exact h i hi

/-- Splitting off one conjunct, by Mathlib's `Finset.prod_insert`. -/
example (s : Finset ℕ) (a : ℕ) (ha : a ∉ s) (h : P a ≤ Q a) :
    (∏ i ∈ insert a s, P i) * B ≤ B * Q a * ∏ i ∈ s, P i := by
  rw [Finset.prod_insert ha]
  sep_cancel
  exact h

/-! ### Pulling out -/

/-- An existential and a pure fact inside a conjunction become a variable and a hypothesis. -/
example (h : ∀ n, n > 0 → P n * B ≤ C) : (⨆ n, P n * ⌜n > 0⌝) * B ≤ C := by
  sep_pull n hn
  exact h n hn

/-- A disjunction gives one goal per disjunct. -/
example (h₁ : C * A ≤ D) (h₂ : C * B ≤ D) : C * (A ⊔ B) ≤ D := by
  sep_pull
  · exact h₁
  · exact h₂

/-- A false pure fact closes the goal. -/
example : ⌜False⌝ * A ≤ B := by
  sep_pull h
  exact h.elim

/-! ### Using a wand -/

/-- The wand's premise is cancelled from the rest, and its conclusion joins it. -/
example (h : B * C ≤ D) : C * (A -∗ B) * A ≤ D := by
  sep_mp
  exact h

/-- Closed when nothing is left. -/
example : A * (A -∗ B) * C ≤ C * B := by
  sep_mp

/-- When the premise is not among the resources, what it needs is left. -/
example (h : C ≤ A) : C * (A -∗ B) ≤ B := by
  sep_mp
  sep_cancel [h]
  sep_solve

/-- A pattern chooses the wand. -/
example : A * (D -∗ C) * (A -∗ B) ≤ B * (D -∗ C) := by
  sep_mp (A -∗ _)

/-! ### Search -/

example : B ≤ (A -∗ (C -∗ A * B * C)) := by sep_auto

example (h : ∀ n, n > 0 → P n * B ≤ C) : (⨆ n, P n * ⌜n > 0⌝) * B ≤ C := by sep_auto

/-- A witness, found by unification, and its pure fact. -/
example : P 2 * B ≤ (⨆ n : ℕ, P n * ⌜n = 2⌝) * B := by sep_auto

example : A * B ≤ ((⨆ n : ℕ, P n * ⌜n = 2⌝) ⊔ A) * B := by sep_auto

/-- Conjunction on the right, wands on the left. -/
example : A * (A -∗ B) * C ≤ C * B ⊓ (B * C) := by sep_auto

/-- A chain of wands. -/
example : A * (A -∗ B) * (B -∗ C) ≤ C := by sep_auto

/-- Resources are not duplicated, and the search fails. -/
example : A * B ≤ A * B := by
  fail_if_success (have : A * B ≤ A * A * B := by sep_auto)
  sep_auto

end SepAlgTest.Auto
