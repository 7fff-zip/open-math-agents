import FormalConjectures.ErdosProblems.«368»

-- Reduction Erdos368.erdos_368.upper_bound.R1 of Erdős Problem 368 (upper bound)
-- Credit: @Oceanswave

/-!
# `maxPrimeFac`-Free & `rpow`-Free Smooth-Consecutive Reduction of Erdős Problem 368 (upper bound)

Reduces Erdős Problem 368 upper bound
(`∀ ε > 0, ∃ᶠ n in atTop, (Erdos368.F n : ℝ) < Real.log n ^ (2 + ε)`) into two exact, lossless
components:
1. `H1`: **Largest-Prime-Factor Membership & Integer-Power `rpow`-Elimination Bridge** — uses
   `Nat.prime_maxPrimeFac_of_one_lt` and `Nat.maxPrimeFac_dvd` (for `n ≥ 1`, where `n * (n + 1) ≥ 2`)
   to specialize universal prime-divisor bounds `p ^ k < (log n) ^ (2 * k + 1)` to `F n`, and lifts
   the resulting rational-exponent bound `2 + 1 / k ≤ 2 + ε` into `∃ᶠ n in atTop, F n < (log n)^(2 + ε)`.
2. `H2`: **`maxPrimeFac`-Free & `rpow`-Free Prime-Divisor Core** — eliminates `Erdos368.F`,
   `Nat.maxPrimeFac`, `ε : ℝ`, `Real.rpow`, and `∃ᶠ ... in atTop` completely: for every `k ≥ 1`
   and every `N : ℕ`, there exists `n ≥ N` such that every prime `p ∣ n * (n + 1)` satisfies
   `(p : ℝ) ^ k < Real.log (n : ℝ) ^ (2 * k + 1)`.
-/

namespace OMA.R_Erdos368_erdos_368_upper_bound_R1

open Filter

/-- Largest-prime-factor membership and integer-power `rpow`-elimination bridge: unbounded `n`
whose prime factors of `n * (n + 1)` satisfy `p ^ k < (log n) ^ (2 * k + 1)` imply
`Erdos368.erdos_368.upper_bound`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ p : ℕ, p.Prime → p ∣ n * (n + 1) → (p : ℝ) ^ k < Real.log (n : ℝ) ^ (2 * k + 1)) →
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, (Erdos368.F n : ℝ) < Real.log n ^ (2 + ε)

/-- `maxPrimeFac`-free and `rpow`-free prime-divisor core: for every `k ≥ 1` and `N : ℕ`, there
exists `n ≥ N` such that every prime `p ∣ n * (n + 1)` satisfies
`(p : ℝ) ^ k < Real.log (n : ℝ) ^ (2 * k + 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ p : ℕ, p.Prime → p ∣ n * (n + 1) → (p : ℝ) ^ k < Real.log (n : ℝ) ^ (2 * k + 1)

theorem main : H1 → H2 → type_of% @Erdos368.erdos_368.upper_bound := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos368_erdos_368_upper_bound_R1
