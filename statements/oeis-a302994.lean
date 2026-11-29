import Mathlib

/-!
# OEIS A302994: number of bi-unitary abundant numbers < 10^n

Source: https://oeis.org/A302994
Credit: Sudharsan Rajendiran

A302994(n) is the number of bi-unitary abundant numbers below 10^n (offset 1), where k is
bi-unitary abundant if bsigma(k) > 2k, and bsigma(k) is the sum of the bi-unitary divisors d of k:
the divisors d of k such that the greatest common unitary divisor of d and k/d is 1. The entry
conjectures that lim_{n→∞} a(n)/10^n = 0.15... is the density of bi-unitary abundant numbers. We
state: a(n)/10^n converges to a limit d with 0.15 ≤ d < 0.16 (reading 0.15... as a decimal
expansion beginning 0.15).

Conventions: u is a unitary divisor of m when u ∣ m and gcd(u, m/u) = 1; d is a bi-unitary divisor
of k when 1 is the only common unitary divisor of d and k/d. Positive integers k with
1 ≤ k < 10^n are counted.
-/

namespace OMA.S_oeis_a302994

/-- The unitary divisors of `m`. -/
def unitaryDivisors (m : ℕ) : Finset ℕ := m.divisors.filter (fun u => Nat.Coprime u (m / u))

/-- The sum of the bi-unitary divisors of `k`. -/
def bsigma (k : ℕ) : ℕ :=
  ∑ d ∈ k.divisors.filter (fun d => unitaryDivisors d ∩ unitaryDivisors (k / d) = {1}), d

/-- A302994(n): the number of bi-unitary abundant numbers `k` with `1 ≤ k < 10^n`. -/
def a (n : ℕ) : ℕ := ((Finset.Ico 1 (10 ^ n)).filter (fun k => 2 * k < bsigma k)).card

theorem main :
    ∃ d : ℝ, 15 / 100 ≤ d ∧ d < 16 / 100 ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / 10 ^ n) Filter.atTop (nhds d) := by
  sorry

end OMA.S_oeis_a302994
