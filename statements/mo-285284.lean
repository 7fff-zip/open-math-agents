import Mathlib

/-!
# Monosemirings versus semigroups

Source: https://mathoverflow.net/questions/285284

Question (MathOverflow 285284). A semiring `(S, +, ·)` here means that both operations are
associative and that `·` distributes over `+` on both sides. It is a monosemiring if
`x · y = x + y` for all `x, y`. So a monosemiring is a semigroup with extra properties, and one
might guess that every semigroup extends to a monosemiring by taking `+ = ·`. What is the exact
difference between a monosemiring and a semigroup?

`main` states the answer given in the comments: a semigroup `(S, ·)` carries an operation `+`
making `(S, +, ·)` a monosemiring exactly when `·` is left and right self-distributive,
`x (y z) = (x y) (x z)` and `(x y) z = (x z) (y z)`; and not every semigroup has this property.
-/

namespace OMA.S_mo_285284

/-- The semigroup `S` extends to a monosemiring: there is an associative `add` over which the
multiplication distributes on both sides, and which agrees with the multiplication. -/
def ExtendsToMonosemiring (S : Type) [Semigroup S] : Prop :=
  ∃ add : S → S → S,
    (∀ x y z : S, add (add x y) z = add x (add y z)) ∧
    (∀ x y z : S, x * add y z = add (x * y) (x * z)) ∧
    (∀ x y z : S, add x y * z = add (x * z) (y * z)) ∧
    (∀ x y : S, x * y = add x y)

/-- A semigroup extends to a monosemiring iff it is left and right self-distributive, and
some semigroup does not extend to a monosemiring. -/
theorem main :
    (∀ (S : Type) [Semigroup S], ExtendsToMonosemiring S ↔
      ((∀ x y z : S, x * (y * z) = x * y * (x * z)) ∧
        (∀ x y z : S, x * y * z = x * z * (y * z)))) ∧
    ∃ (S : Type) (_ : Semigroup S), ¬ ExtendsToMonosemiring S := by
  sorry

end OMA.S_mo_285284
