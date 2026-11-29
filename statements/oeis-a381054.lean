import Mathlib

/-!
# OEIS A381054: least k with floor(sqrt(n*k/d(n*k))) - floor(sqrt(d(n*k))) = 1

Source: https://oeis.org/A381054
Credit: @max-otc

Here d(k) is the largest divisor of k that is at most sqrt(k), and a(n) is the least k ≥ 1 with floor(sqrt(n*k/d(n*k))) - floor(sqrt(d(n*k))) = 1 (offset 1).
Claim: for n ≥ 9, a(n) < (isqrt n - 1)^2 iff n is composite, and a(n) = (isqrt n - 1)^2 iff n is prime.
The difference is taken in ℤ.
Not stated here: the general-m conjecture for the sequences a_m (the site says only m = 0, 1 are settled, and its n > m^2+1 threshold does not match the n ≥ 9 form for m = 1), and the informal comments about factoring.
-/

namespace OMA.S_oeis_a381054

/-- Largest divisor of k that is at most sqrt k (that is, d*d ≤ k); 0 if k = 0. -/
def dd (k : ℕ) : ℕ := ((Nat.divisors k).filter (fun d => d * d ≤ k)).sup id

/-- The defining condition on k for a given n. -/
def Cond (n k : ℕ) : Prop :=
  ((Nat.sqrt (n * k / dd (n * k)) : ℕ) : ℤ) - ((Nat.sqrt (dd (n * k)) : ℕ) : ℤ) = 1

/-- a(n): the least k ≥ 1 satisfying the condition. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ Cond n k}

theorem main : ∀ n : ℕ, 9 ≤ n →
    ((a n < (Nat.sqrt n - 1) ^ 2 ↔ ¬ n.Prime) ∧
     (a n = (Nat.sqrt n - 1) ^ 2 ↔ n.Prime)) := by
  sorry

end OMA.S_oeis_a381054
