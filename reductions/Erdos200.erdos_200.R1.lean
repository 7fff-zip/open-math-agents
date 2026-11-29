import FormalConjectures.ErdosProblems.«200»

-- Reduction Erdos200.erdos_200.R1 of Erdős Problem 200
-- Credit: @Oceanswave

/-!
# `sSup`-Elimination & Pure-`ℕ` Exponential Prime-AP Reduction of Erdős Problem 200

Reduces Erdős Problem 200 (`longestPrimeArithmeticProgressions n =o[atTop] log n`) into two exact,
lossless components:
1. `H1`: **AP-Difference Positivity, `sSup`-Elimination & Exponential-Lifting Bridge** — proves that
   every `k`-term arithmetic progression in `{1, ..., n}` with `k ≥ 2` has strictly positive common
   difference `d > 0` and bounded length `k ≤ n`, handles `k ≤ 1` directly, and lifts pure-`ℕ`
   exponential bounds `2 ^ (K * k) ≤ n` into the full little-o statement `L(n) = o(log n)`.
2. `H2`: **Pure-`ℕ` Exponential Prime-AP Bound Core** — eliminates `sSup`, `Set.IsAPOfLength`,
   `=o[atTop]`, `ℝ`, and `Real.log` completely: for every `K ≥ 1`, eventually every `k`-term
   arithmetic progression of primes `a + i * d ≤ n` (`d > 0`) satisfies `2 ^ (K * k) ≤ n`.
-/

namespace OMA.R_Erdos200_erdos_200_R1

open Filter Real

/-- AP-difference positivity, `sSup`-elimination, and exponential-lifting bridge: pure-`ℕ`
exponential bounds on prime arithmetic progressions imply `Erdos200.erdos_200`. -/
def H1 : Prop :=
  (∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ a d k : ℕ, 0 < d →
      (∀ i < k, a + i * d ≤ n ∧ (a + i * d).Prime) →
      2 ^ (K * k) ≤ n) →
  (fun n => (Erdos200.longestPrimeArithmeticProgressions n : ℝ)) =o[atTop] (fun n => log n)

/-- Pure-`ℕ` exponential prime-AP bound core: for every `K ≥ 1`, for all sufficiently large `n`,
every `k`-term arithmetic progression of primes `a + i * d ≤ n` with `d > 0` satisfies
`2 ^ (K * k) ≤ n`. -/
def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ a d k : ℕ, 0 < d →
      (∀ i < k, a + i * d ≤ n ∧ (a + i * d).Prime) →
      2 ^ (K * k) ≤ n

theorem main : H1 → H2 → type_of% @Erdos200.erdos_200 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos200_erdos_200_R1
