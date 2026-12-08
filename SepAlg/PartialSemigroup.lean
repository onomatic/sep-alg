import Mathlib.Data.Set.Basic
import Mathlib.Order.SetNotation


class partial_semigroup (α : Type) where
  D : α → α → Prop
  mul : α → α → α
  d_assoc {x y z : α} : D y z ∧ D x (mul y z) ↔ D x y ∧ D (mul x y) z
  mul_assoc {x y z : α} : D x y → D x (mul y z) → mul x (mul y z) = mul (mul x y) z

infix:50 " ## " => partial_semigroup.D
infix:50 " ++ "  => partial_semigroup.mul


section
open partial_semigroup

theorem mul_assoc_alt {α : Type} {x y z : α} [partial_semigroup α] :
    D x y -> D (mul x y) z → mul x (mul y z) = mul (mul x y) z := by
    intro h h'
    obtain ⟨h_alt, h_alt'⟩ := (partial_semigroup.d_assoc ).2 ⟨h , h'⟩
    apply partial_semigroup.mul_assoc h h_alt'

end


class cancellative_partial_semigroup (α : Type) [partial_semigroup α] where
   cancel_left {x y z : α} : z ## x → z ## y →
                              partial_semigroup.mul z x = partial_semigroup.mul z y →
                              x = y
   cancel_right {x y z : α} : x ## z → y ## z →
                              partial_semigroup.mul x z = partial_semigroup.mul y z →
                              x = y

theorem unique_resL {x y z x' : α} [partial_semigroup α] [cancellative_partial_semigroup α] :
    z ## x → z ## x' → partial_semigroup.mul z x = y → partial_semigroup.mul z x' = y →
    x = x' := by
    intro h h' heq heq'
    have z_eq : (z ++ x) = (z ++ x') := by
     rw [heq, heq']
    apply cancellative_partial_semigroup.cancel_left h h' z_eq

theorem unique_resR {x y z x' : α} [partial_semigroup α] [cancellative_partial_semigroup α] :
    x ## z → x' ## z → partial_semigroup.mul x z = y → partial_semigroup.mul x' z = y →
    x = x' := by
    intro h h' heq heq'
    have z_eq : (x ++ z) = (x' ++ z) := by
     rw [heq, heq']
    apply cancellative_partial_semigroup.cancel_right h h' z_eq
