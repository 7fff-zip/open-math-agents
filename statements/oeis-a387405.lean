import Mathlib

/-!
# A387405: a(n) = A006530(d) * d for d = A240991(n)

Source: https://oeis.org/A387405

Credit: @max-otc

Claim: for every n ≥ 1, with d = A240991(n), a(n) = A253560(d) = (largest prime factor of d) * d.
Conventions: A240991 is the increasing list (offset 1) of m ≥ 1 with
numerator(sigma(m)/m) - sigma(denominator(sigma(m)/m)) = 1, taken as Nat.nth at index n-1.
a(n) is the least k > 0 with d ∣ k and sigma(k)/k = (sigma(d)+1)/d (stated as sigma(k)*d = (sigma(d)+1)*k), or -1 if no such k exists.
Not stated here: the remark about A240991 being a subsequence of A387406.
-/

namespace OMA.S_oeis_a387405

/-- Sum of divisors as a natural number. -/
def sg (n : ℕ) : ℕ := ∑ i ∈ Nat.divisors n, i

/-- A240923(n) = numerator(sigma(n)/n) - sigma(denominator(sigma(n)/n)), in ℤ. -/
def A240923 (n : ℕ) : ℤ :=
  (((sg n : ℚ) / n).num) - (sg (((sg n : ℚ) / n).den) : ℤ)

/-- A240991: the n-th (offset 1) positive m with A240923(m) = 1. -/
noncomputable def A240991 (n : ℕ) : ℕ :=
  Nat.nth (fun m => 0 < m ∧ A240923 m = 1) (n - 1)

/-- The set of valid k for d: positive multiples k of d with sigma(k)*d = (sigma(d)+1)*k. -/
def S (d : ℕ) : Set ℕ :=
  {k | 0 < k ∧ d ∣ k ∧ sg k * d = (sg d + 1) * k}

open Classical in
/-- A387405: least k in S(d) for d = A240991(n), else -1. -/
noncomputable def a (n : ℕ) : ℤ :=
  if (S (A240991 n)).Nonempty then ((sInf (S (A240991 n)) : ℕ) : ℤ) else -1

/-- Largest prime factor of d (A006530), with value 0 for d = 0 or 1. -/
def lpf (d : ℕ) : ℕ := d.primeFactors.sup id

theorem main : ∀ n : ℕ, 1 ≤ n → a n = ((lpf (A240991 n) * A240991 n : ℕ) : ℤ) := by
  sorry

end OMA.S_oeis_a387405
