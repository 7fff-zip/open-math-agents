import Mathlib

/-!
# Cases `n = 7, 8` of a conjecture on commutative semigroups

Source: https://mathoverflow.net/questions/504069
Credit: @jarrettbranch

The question asks to prove cases `n = 7, 8` of the conjecture: *given any commutative semigroup `S`
of order `n ≥ 1`, there exist `a, b ∈ S` with `a ≠ b`, an integer `m ≥ ⌊(n-1)/2⌋`, an `m`-element
subset `X = {x_1, …, x_m}` of `S \ {b}` and an `m`-element subset `Y = {y_1, …, y_m}` of `S \ {a}`,
such that `a x_i = b y_i` for each `i`* (`X`, `Y` need not be disjoint). It has been checked by
computer for orders `≤ 8`; a non-computer-assisted proof is wanted.

Conventions:
* `X` and `Y` are given by injective maps `x, y : Fin m → S`, matched by index.
* `main` states the cases `n = 7` and `n = 8`, for semigroups on any finite type.
-/

namespace OMA.S_mo_504069

/-- The conjecture for commutative semigroups of order `n`. -/
def Conj (n : ℕ) : Prop :=
  ∀ (S : Type) [CommSemigroup S] [Fintype S], Fintype.card S = n →
    ∃ a b : S, a ≠ b ∧ ∃ m : ℕ, (n - 1) / 2 ≤ m ∧ ∃ x y : Fin m → S,
      Function.Injective x ∧ Function.Injective y ∧ ∀ i, x i ≠ b ∧ y i ≠ a ∧ a * x i = b * y i

/-- Cases `n = 7, 8` of the conjecture. -/
theorem main : Conj 7 ∧ Conj 8 := by
  sorry

end OMA.S_mo_504069
