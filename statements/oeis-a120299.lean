import Mathlib

/-!
# OEIS A120299: largest prime factor of A000254(n)

Source: https://oeis.org/A120299
Credit: @max-otc

Claim (M. F. Hasler's conjecture): a(n) = gpf(A096617(n)), where A096617(n) is the numerator of n*H_n.
Conventions: offset 2, so n ≥ 2. A000254 is defined by b 0 = 0, b (n+1) = (n+1)*b n + n!, so b n = n!*H_n.
The greatest prime factor is Finset.sup id of Nat.primeFactors. For n ≥ 2 both numbers are ≥ 3, so this agrees with A006530.
Not stated here: the remark that the equality holds if the gpf is always > n (the claim is the equality itself).
-/

namespace OMA.S_oeis_a120299

/-- A000254: b 0 = 0, b (n+1) = (n+1) * b n + n!. -/
def b : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) * b n + n.factorial

/-- Greatest prime factor (0 for inputs with no prime factor). -/
def gpf (m : ℕ) : ℕ := m.primeFactors.sup id

/-- A120299: largest prime factor of A000254(n), for n ≥ 2. -/
def a (n : ℕ) : ℕ := gpf (b n)

/-- A096617: numerator of n * H_n. -/
def c (n : ℕ) : ℕ := ((n : ℚ) * ∑ i ∈ Finset.Icc 1 n, (1 : ℚ) / i).num.natAbs

theorem main : ∀ n : ℕ, 2 ≤ n → a n = gpf (c n) := by
  sorry

end OMA.S_oeis_a120299
