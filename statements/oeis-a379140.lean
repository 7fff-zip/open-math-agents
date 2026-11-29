import Mathlib

/-!
# Primes around powers of 10 with no common digit (OEIS A379140)

Source: https://oeis.org/A379140
Credit: @jarrettbranch

A379140 lists the numbers `k` such that the greatest prime `< 10^k` and the least prime `> 10^k`
share no decimal digits. The comments note a conjecture of Charles R Greathouse IV and conclude:
*If that is the case, this sequence must be finite.*

Conventions:
* `k ≥ 1`. `prevPrime x` is the greatest prime `< x` and `nextPrime x` the least prime `> x`
  (as `sSup` and `sInf`).
* "Share no decimal digits" means no digit of one occurs in `Nat.digits 10` of the other.
* `main` states that the sequence is finite.
-/

namespace OMA.S_oeis_a379140

/-- The greatest prime less than `x`. -/
noncomputable def prevPrime (x : ℕ) : ℕ := sSup {p | p < x ∧ p.Prime}

/-- The least prime greater than `x`. -/
noncomputable def nextPrime (x : ℕ) : ℕ := sInf {p | x < p ∧ p.Prime}

/-- A379140 is finite. -/
theorem main : {k : ℕ | 1 ≤ k ∧ ∀ d ∈ Nat.digits 10 (prevPrime (10 ^ k)),
    d ∉ Nat.digits 10 (nextPrime (10 ^ k))}.Finite := by
  sorry

end OMA.S_oeis_a379140
