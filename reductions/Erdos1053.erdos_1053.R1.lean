import FormalConjectures.ErdosProblems.«1053»

-- Reduction Erdos1053.erdos_1053.R1 of Erdős Problem 1053
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Double-Exponential Reduction of Erdős Problem 1053

Reduces Erdős Problem 1053 (`(σ 1 n : ℝ) / n =o[atTop ⊓ 𝓟 {n | ∃ k, IsPerfectFor n 1 k}] log log n`)
into two exact, lossless components:
1. `H1`: **Double-Log Inversion, `IsPerfectFor` Unfolding & Infimum-Filter Bridge** — unfolds
   `Nat.IsPerfectFor n 1 k` (`0 < n ∧ σ 1 n = k * n`), cancels `n` in `(σ 1 n : ℝ) / n = k`,
   inverts the pure-`ℕ` double-exponential bound `2 ^ (2 ^ (C * k)) ≤ n` via two applications of
   `Real.log_le_log`, and concludes the `IsLittleO` bound along `atTop ⊓ 𝓟 ...`.
2. `H2`: **Pure-`ℕ` Double-Exponential Multiperfect Lower-Bound Core** — eliminates `ℝ`, `Real.log`,
   `IsLittleO`, `Filter.inf`, `Filter.principal`, and `Nat.IsPerfectFor`: for every `C ≥ 1`, there
   exists `N` such that every `k`-perfect `n ≥ N` (`0 < n ∧ σ 1 n = k * n`) satisfies
   `2 ^ (2 ^ (C * k)) ≤ n`.
-/

namespace OMA.R_Erdos1053_erdos_1053_R1

open ArithmeticFunction Filter
open scoped ArithmeticFunction.sigma Classical

/-- Double-log inversion, `IsPerfectFor` unfolding, and infimum-filter bridge: pure-`ℕ`
double-exponential lower bounds `2 ^ (2 ^ (C * k)) ≤ n` on `k`-perfect numbers imply
`Erdos1053.erdos_1053`. -/
def H1 : Prop :=
  (∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 0 < n → σ 1 n = k * n →
    2 ^ (2 ^ (C * k)) ≤ n) →
  (fun n : ℕ => (σ 1 n : ℝ) / (n : ℝ)) =o[atTop ⊓ 𝓟 {n : ℕ | ∃ k, Nat.IsPerfectFor n 1 k}]
    (fun n : ℕ => Real.log (Real.log (n : ℝ)))

/-- Pure-`ℕ` double-exponential multiperfect lower-bound core: for every `C ≥ 1`, there exists `N`
such that every `n ≥ N` with `0 < n` and `σ 1 n = k * n` satisfies `2 ^ (2 ^ (C * k)) ≤ n`. -/
def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 0 < n → σ 1 n = k * n →
    2 ^ (2 ^ (C * k)) ≤ n

theorem main : H1 → H2 → type_of% @Erdos1053.erdos_1053 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1053_erdos_1053_R1
