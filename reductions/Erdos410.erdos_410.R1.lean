import FormalConjectures.ErdosProblems.«410»

-- Reduction Erdos410.erdos_410.R1 of Erdős Problem 410
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Exponential-Growth Reduction of Erdős Problem 410

Reduces Erdős Problem 410
(`∀ n > 1, Tendsto (fun k : ℕ ↦ ((sigma 1)^[k] n : ℝ) ^ (1 / (k : ℝ))) atTop atTop`)
into two exact, lossless components:
1. `H1`: **`rpow`-Inversion & Exponential-Growth Bridge** — lifts pure-`ℕ` eventual exponential
   lower bounds `M ^ k ≤ (sigma 1)^[k] n` (for every `M : ℕ`) through `(·) ^ (1 / (k : ℝ))` into
   full real divergence `Tendsto (fun k => ((sigma 1)^[k] n : ℝ) ^ (1 / (k : ℝ))) atTop atTop`.
2. `H2`: **Pure-`ℕ` Iterated-Sigma Exponential-Growth Core** — eliminates `ℝ`, `Real.rpow`,
   division, and `Filter.Tendsto` completely: for every `n ≥ 2` and `M : ℕ`, there exists `K`
   such that for all `k ≥ K`, `M ^ k ≤ (ArithmeticFunction.sigma 1)^[k] n`.
-/

namespace OMA.R_Erdos410_erdos_410_R1

open ArithmeticFunction Filter

/-- `rpow`-inversion and exponential-growth bridge: pure-`ℕ` eventual bounds `M ^ k ≤ (sigma 1)^[k] n`
imply `Erdos410.erdos_410`. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → M ^ k ≤ (sigma 1)^[k] n) →
  ∀ n > 1, Tendsto (fun k : ℕ ↦ ((sigma 1)^[k] n : ℝ) ^ (1 / (k : ℝ))) atTop atTop

/-- Pure-`ℕ` iterated-sigma exponential-growth core: for every `n ≥ 2` and `M : ℕ`, for all
sufficiently large `k`, `M ^ k ≤ (sigma 1)^[k] n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → M ^ k ≤ (sigma 1)^[k] n

theorem main : H1 → H2 → type_of% @Erdos410.erdos_410 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos410_erdos_410_R1
