import Mathlib

/-!
# OEIS A275687: First sexy-prime quadruple members at decimal length 10^n

Source: https://oeis.org/A275687

A133449 instead requires four consecutive primes separated by 6.
The conjecture says the two searches have the same smallest result
at each specified power-of-10 digit length.
-/

namespace OMA.S_oeis_a275687

def IsQuadrupleStart (p : ℕ) : Prop :=
  ∀ i < 4, (p + 6 * i).Prime

def IsQuadrupleMember (p : ℕ) : Prop :=
  ∃ first i : ℕ, i < 4 ∧ IsQuadrupleStart first ∧ p = first + 6 * i

def IsConsecutiveQuadrupleStart (p : ℕ) : Prop :=
  IsQuadrupleStart p ∧
    ∀ q : ℕ, p < q → q < p + 18 → q.Prime → q = p + 6 ∨ q = p + 12

theorem main :
    ∀ n : ℕ, 0 < n → ∃ p : ℕ,
      IsLeast {p | 10 ^ (10 ^ n - 1) ≤ p ∧ p < 10 ^ (10 ^ n) ∧ IsQuadrupleMember p} p ∧
      IsLeast {p | 10 ^ (10 ^ n - 1) ≤ p ∧ IsConsecutiveQuadrupleStart p} p := by
  sorry

end OMA.S_oeis_a275687
