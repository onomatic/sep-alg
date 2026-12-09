import SepAlg.Tactic

/-!
# Test: named factors

`x ∷ A` is `A` named `x`. Naming the factors on the left of an entailment makes it read as a
context, and lets tactics refer to a factor by name: `sep_mp h using [b, d] as q` uses the wand
named `h`, its premise from the factors named `b` and `d`, and names its conclusion `q`. Names
change nothing proved, so they need no proof mode: the left-hand side of `≤` is the context.
-/

namespace SepAlgTest.Named

open SepAlg

variable {ρ : Type} [partial_semigroup ρ] [partial_monoid ρ] [commutative_partial_semigroup ρ]
variable (A B C D Q R : Assertion ρ)

/-- A name is the term itself. -/
example : (x ∷ A) = A := rfl

/--
info: x ∷ A * y ∷ (B -∗ C) ≤ C : Prop
-/
#guard_msgs in
#check (x ∷ A * y ∷ (B -∗ C) ≤ C)

/-- "B and D against this wand": the premise from the factors named, the conclusion named. -/
example (k : Q * (A * C) ≤ R) : A * B * C * D * (B * D -∗ Q) ≤ R := by
  sep_name a b c d h
  sep_mp h using [b, d] as q
  -- q ∷ Q * (a ∷ A * c ∷ C) ≤ R
  exact k

/-- The premise from fewer factors than it needs is left as the goal `premise`, first. -/
example (hB : B ≤ B * D) (k : Q * (A * C) ≤ R) : A * B * C * (B * D -∗ Q) ≤ R := by
  sep_name a b c h
  sep_mp h using [b]
  case premise => exact hB
  exact k

/-- Of two wands, the one named. -/
example (k : C * (A -∗ B) ≤ R) : A * (A -∗ B) * (A -∗ C) ≤ R := by
  sep_name a w₁ w₂
  sep_mp w₂
  exact k

/-- A pattern without a name matches through names. -/
example (k : C * (A -∗ B) ≤ R) : A * (A -∗ B) * (A -∗ C) ≤ R := by
  sep_name a w₁ w₂
  sep_mp (A -∗ C)
  exact k

/-- `_` leaves a factor unnamed. -/
example (k : B * C ≤ R) : C * (A -∗ B) * A ≤ R := by
  sep_name _ h
  sep_mp h
  exact k

/-- A named hint for `sep_cancel` picks the factor by name. -/
example (h : A ≤ C) : A * A ≤ C * A := by
  sep_name x y
  sep_cancel [(?_ : x ∷ _ ≤ C), le_refl A]
  exact h

/-- Without hints, names are not looked at: a named factor cancels against the same term. -/
example (h : B ≤ D) : A * B ≤ D * A := by
  sep_name x y
  sep_cancel
  exact h

/-- Search sees through names. -/
example : A * (A -∗ B) * C ≤ C * B := by
  sep_name a h c
  sep_auto

/-- Names written in a statement. -/
example (k : B ≤ R) : (a ∷ A * h ∷ (A -∗ B)) ≤ R := by
  sep_mp h
  exact k

/-- The generic `name_factors` and `res_mp`, for Heyting implication. -/
example {H : Type} [HeytingAlgebra H] (a b c d : H) (k : b ⊓ c ≤ d) : (a ⇨ b) ⊓ c ⊓ a ≤ d := by
  name_factors f y x
  res_mp f using [x] as z
  exact k

/--
error: name_factors: 3 names for 2 factors
-/
#guard_msgs in
example : A * B ≤ B * A := by
  sep_name x y z

/--
error: res_mp: no factor named `z`
-/
#guard_msgs in
example : A * (A -∗ B) ≤ B := by
  sep_name a h
  sep_mp h using [z]

end SepAlgTest.Named
