import Mathlib

/-!
# OEIS A097590: partial sums of the lesser Fortunate numbers

Source: https://oeis.org/A097590
Credit: @max-otc

Claim: with F(n) = a(n) / A007504(n), where A007504(n) is the sum of the first n primes, F(n) tends to Pi/2 as n tends to infinity.
Conventions: offset 2. The lesser Fortunate number A055211(i) is the least m > 1 such that (product of the first i primes) - m is prime.
a(n) = sum of A055211(i) for i = 2..n. The primes are indexed from 0 via Nat.nth Nat.Prime.
-/

namespace OMA.S_oeis_a097590

/-- Product of the first `n` primes. -/
noncomputable def primorialN (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- A055211: least m > 1 such that the n-th primorial minus m is prime. -/
noncomputable def fortunate (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 < m ∧ Nat.Prime (primorialN n - m)}

/-- A097590: sum of A055211(i) for i = 2..n. -/
noncomputable def a (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 2 n, fortunate i

/-- A007504: sum of the first n primes. -/
noncomputable def primeSum (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, Nat.nth Nat.Prime i

theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (primeSum n : ℝ))
    Filter.atTop (nhds (Real.pi / 2)) := by
  sorry

end OMA.S_oeis_a097590
