import Mathlib

/-!
# Convergence of the reciprocal sum over integers divisible by their sum of prime factors

Source: https://mathoverflow.net/questions/416579
Credit: Sudharsan Rajendiran

For `n = ∏ p_k^(α_k)` let `A(n) = ∑ α_k p_k` (the sum of the prime factors of `n` with
multiplicity, studied by Erdos). Let `E = {n : A(n) ∣ n, A(n) < n} = {16, 27, 30, 60, 70, 72, 84,
105, 150, ...}`. The question asks whether the series `∑_{n ∈ E} 1/n` converges (numerically about
`0.367` after `10^6` terms); we state that it converges.

Conventions: `A(n)` is the sum of `Nat.primeFactorsList n` (so `A(1) = 0`, and `1 ∉ E` since
`0 ∤ 1`); convergence is summability of `n ↦ 1/n` over `n ∈ E`, written with an indicator.
-/

namespace OMA.S_mo_416579

/-- `A(n) = ∑ α_k p_k`: the sum of the prime factors of `n` counted with multiplicity. -/
def A (n : ℕ) : ℕ :=
  (Nat.primeFactorsList n).sum

/-- The set `E = {n ≥ 1 : A(n) ∣ n, A(n) < n}`. -/
def E : Set ℕ :=
  {n | 0 < n ∧ A n ∣ n ∧ A n < n}

theorem main :
    Summable (fun n : ℕ => E.indicator (fun m : ℕ => (1 : ℝ) / m) n) := by
  sorry

end OMA.S_mo_416579
