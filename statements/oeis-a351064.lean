import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A351064: The positive integers that require five distinct-exponent powers

Source: https://oeis.org/A351064 (Alberto Zanoni)
Credit: @Alienchisel

A351064(n) is the smallest number of positive perfect powers with
distinct exponents (each at least two) that sum to n. Summands equal
to one can use the smallest exponents unused by other summands, since
this reassignment does not change the sum or the number of summands.
-/

namespace OMA.S_oeis_a351064

open scoped BigOperators

/-- A representation using exactly m summands and a distinct exponent for each one. -/
def HasRepresentation (n m : ℕ) : Prop :=
  ∃ exponents : Finset ℕ, ∃ base : ℕ → ℕ,
    exponents.card = m ∧
    (∀ e ∈ exponents, 2 ≤ e ∧ 0 < base e) ∧
    (∑ e ∈ exponents, base e ^ e) = n

theorem main : ∀ n : ℕ, 0 < n →
    ((HasRepresentation n 5 ∧ ∀ m : ℕ, m < 5 → ¬ HasRepresentation n m) ↔
      n ∈ ({15, 23, 55, 62, 71} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a351064
