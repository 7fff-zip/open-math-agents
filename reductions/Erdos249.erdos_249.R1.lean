import FormalConjectures.ErdosProblems.«249»

-- Reduction Erdos249.erdos_249.R1 of Erdős Problem 249
-- Credit: @Oceanswave

/-!
# Exact Dyadic Tail-Bound & Pure-`ℕ` Finite-Sum Irrationality Reduction of Erdős Problem 249

Reduces Erdős Problem 249 (`Irrational (∑' n : ℕ, (φ n : ℝ) / (2 ^ n))`) into two exact,
lossless components:
1. `H1`: **Summability, Exact Tail Bounds (`0 < R(M) ≤ M + 2`) & Rational-Exclusion Bridge** —
   proves convergence of `∑' n, φ(n) / 2^n`, establishes the exact dyadic splitting
   `2^M * S = P(M) + R(M)` with `P(M) = ∑_{n ≤ M} φ(n) * 2^(M - n)` and tight tail bounds
   `0 < R(M) ≤ M + 2` (from `∑ k / 2^k = 2`), and shows that pure-`ℕ` exclusion of `p * 2^M` from
   `(q * P(M), q * P(M) + q * (M + 2)]` for some `M` proves `Irrational S`.
2. `H2`: **Pure-`ℕ` Dyadic Rational-Exclusion Core** — eliminates `Irrational`, `tsum` (`∑'`), `ℝ`,
   `ℚ`, and division completely: for all `p, q : ℕ` with `1 ≤ q`, there exists `M` such that
   either `p * 2^M ≤ q * P(M)` or `q * P(M) + q * (M + 2) < p * 2^M`.
-/

namespace OMA.R_Erdos249_erdos_249_R1

open scoped Nat

/-- Summability, exact dyadic tail bounds (`0 < R(M) ≤ M + 2`), and rational-exclusion bridge:
pure-`ℕ` dyadic exclusion of `p * 2^M` from `(q * P(M), q * P(M) + q * (M + 2)]` implies
`Erdos249.erdos_249`. -/
def H1 : Prop :=
  (∀ p q : ℕ, 1 ≤ q → ∃ M : ℕ,
    p * 2 ^ M ≤ q * (∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)) ∨
    q * (∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)) + q * (M + 2) < p * 2 ^ M) →
  Irrational (∑' n : ℕ, (φ n : ℝ) / (2 ^ n : ℝ))

/-- Pure-`ℕ` dyadic rational-exclusion core: for every `p, q : ℕ` with `1 ≤ q`, there exists `M`
such that `p * 2^M` falls outside `(q * P(M), q * P(M) + q * (M + 2)]`, where
`P(M) = ∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)`. -/
def H2 : Prop :=
  ∀ p q : ℕ, 1 ≤ q → ∃ M : ℕ,
    p * 2 ^ M ≤ q * (∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)) ∨
    q * (∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)) + q * (M + 2) < p * 2 ^ M

theorem main : H1 → H2 → type_of% @Erdos249.erdos_249 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos249_erdos_249_R1
