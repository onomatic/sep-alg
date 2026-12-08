import SepAlg.PartialSemigroup

class partial_monoid (α : Type) [partial_semigroup α] where
   E : Set α
   unit_existL {x : α} : ∃e∈E, e ## x
   unit_existR {x : α} : ∃e∈E, x ## e
   unit_addL {x e : α} : e ∈ E → e ## x → partial_semigroup.mul e x = x
   unit_addR {x e : α} : e ∈ E → x ## e → partial_semigroup.mul x e = x
   units_eq {e e' : α} : e ∈ E → e' ∈ E → e ## e' → e = e'


class commutative_partial_semigroup (α : Type) [partial_semigroup α] where
  D_commutative {x y : α} : x ## y ↔ y ## x
  mul_commutative {x y : α} : x ## y → partial_semigroup.mul x y = partial_semigroup.mul y x

class unital_partial_monoid (α : Type) [partial_semigroup α] [partial_monoid α] where
  zero : α
  units_are_zero : partial_monoid.E = {zero}

/-- Positivity (also called conicality): a defined product is a unit only if both factors are
units. Resources cannot cancel each other out. -/
class positive_partial_monoid (α : Type) [partial_semigroup α] [partial_monoid α] : Prop where
  positive_left {x y : α} : x ## y → partial_semigroup.mul x y ∈ partial_monoid.E →
    x ∈ partial_monoid.E
  positive_right {x y : α} : x ## y → partial_semigroup.mul x y ∈ partial_monoid.E →
    y ∈ partial_monoid.E

class abbrev pas (α : Type) := partial_semigroup α,
                               commutative_partial_semigroup α

instance {α : Type} [partial_semigroup α] [commutative_partial_semigroup α] : pas α where

class abbrev pam (α : Type) := pas α,
                               partial_monoid α

instance {α : Type} [pas α] [partial_monoid α] : pam α where
