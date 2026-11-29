import Mathlib

/-!
# Siegel's conjecture on the density of irregular primes (OEIS A105018)

Source: https://oeis.org/A105018
Credit: @jarrettbranch

A105018 lists the indices `i` such that the `i`-th prime is irregular. Its comments quote Siegel's
conjecture (1964) on the limiting proportion of such indices, `1 - 1/√e`. (The comment writes the
limit as `a(n)/n`; since `a(n)` is the `n`-th index, the proportion of irregular primes among the
first `N` primes is `n/a(n)`, and it is this proportion that Siegel's heuristic gives as
`1 - e^{-1/2}`.)

Conventions:
* A prime `p` is irregular if it divides the numerator of some Bernoulli number `B_k` with `k` even,
  `2 ≤ k ≤ p - 3`. Mathlib's `bernoulli` is used (the sign convention for `B_1` is irrelevant here).
* `main` states that the proportion of irregular primes among `p_1, …, p_N` tends to `1 - e^{-1/2}`.
-/

namespace OMA.S_oeis_a105018

open Filter Topology

/-- `p` is an irregular prime. -/
def Irregular (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, Even k ∧ 2 ≤ k ∧ k + 3 ≤ p ∧ (p : ℤ) ∣ (bernoulli k).num

/-- The number of irregular primes among the first `N` primes. -/
noncomputable def count (N : ℕ) : ℕ := Nat.card {i : ℕ // i < N ∧ Irregular (Nat.nth Nat.Prime i)}

/-- Siegel's conjecture. -/
theorem main : Tendsto (fun N : ℕ => (count N : ℝ) / N) atTop (𝓝 (1 - Real.exp (-(1 / 2)))) := by
  sorry

end OMA.S_oeis_a105018
