import Mathlib

/-!
# OEIS A254312: array of m with m < S(m), conjecture

Source: https://oeis.org/A254312
Credit: @max-otc

Claim: the array A(n,k), n,k ≥ 1, contains without duplication exactly the natural numbers m ≥ 1 with m < S(m), where S is as in A257480 (so the array is a permutation of A254311).
Conventions: n,k ≥ 1; a(n) = floor(n*log 3/log(3/2)) (A117630); A is computed over ℤ with exact division by 6 (numerator is divisible by 6 in the OEIS data); S(m) is computed in ℚ with v the 2-adic valuation.
-/

namespace OMA.S_oeis_a254312

/-- Beatty sequence A117630: floor(n*log 3/log(3/2)). -/
noncomputable def a (n : ℕ) : ℕ := ⌊(n : ℝ) * Real.log 3 / Real.log (3 / 2)⌋₊

/-- The array entry A(n,k). -/
noncomputable def A (n k : ℕ) : ℤ :=
  ((2 : ℤ) ^ (a n) * (6 * (k : ℤ) - (3 - (-1 : ℤ) ^ (a n)) * (1 - (-1 : ℤ) ^ n) / 2)
    - 2 ^ n + 4) / 6

/-- F(x) = (3x+1)/2^v(3x+1). -/
def F (x : ℕ) : ℕ := (3 * x + 1) / 2 ^ (padicValNat 2 (3 * x + 1))

/-- S(n) from A257480. -/
def S (n : ℕ) : ℚ :=
  (3 + (3 / 2 : ℚ) ^ (padicValNat 2 (1 + F (4 * n - 3))) * ((1 + F (4 * n - 3) : ℕ) : ℚ)) / 6

theorem main :
    Set.InjOn (fun p : ℕ × ℕ => A p.1 p.2) {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2} ∧
    (fun p : ℕ × ℕ => A p.1 p.2) '' {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2}
      = {m : ℤ | 1 ≤ m ∧ ((m : ℚ) < S m.toNat)} := by
  sorry

end OMA.S_oeis_a254312
