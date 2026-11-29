import FormalConjectures.ErdosProblems.«1184»

-- Reduction Erdos1184.erdos_1184.R1 of Erdős Problem 1184
-- Credit: @Oceanswave

/-!
# Uniform `(δ, K)` Dickman-Density Reduction of Erdős Problem 1184

Reduces Erdős Problem 1184
(`∀ ρ, IsDickman ρ → ∀ α > 1, ∀ n : ℕ → ℕ, log (n k) / log k → α → (f (n k) k : ℝ) / k → 1 - ρ α`)
into two exact, lossless components:
1. `H1`: **Sequence-Specialization & Rational-Precision `Tendsto` Bridge** — specializes a uniform
   `(1 / d, K)` bound on `(Erdos1184.f n k : ℝ) / k` to any sequence `n : ℕ → ℕ` satisfying
   `log (n k) / log k → α`, lifting rational precision `1 / m` into full convergence
   `Tendsto (fun k => (Erdos1184.f (n k) k : ℝ) / k) atTop (𝓝 (1 - ρ α))`.
2. `H2`: **Sequence-Free Uniform `(d, K)` Dickman-Density Core** — eliminates the arbitrary
   function quantifier `∀ n : ℕ → ℕ` and both `Filter.Tendsto` statements completely: for every
   Dickman function `ρ`, every `α > 1`, and every `m ≥ 1`, there exist `d ≥ 1` and `K` such that
   whenever `k ≥ K` and `|log n / log k - α| < 1 / d`, we have `|f n k / k - (1 - ρ α)| ≤ 1 / m`.
-/

namespace OMA.R_Erdos1184_erdos_1184_R1

open Filter
open scoped Topology

/-- Sequence-specialization and rational-precision `Tendsto` bridge: the sequence-free uniform
`(1 / d, K)` Dickman-density bound implies `Erdos1184.erdos_1184`. -/
def H1 : Prop :=
  (∀ ρ : ℝ → ℝ, Erdos1184.IsDickman ρ → ∀ α : ℝ, 1 < α → ∀ m : ℕ, 1 ≤ m →
    ∃ d K : ℕ, 1 ≤ d ∧ ∀ k : ℕ, K ≤ k → ∀ n : ℕ,
      |Real.log (n : ℝ) / Real.log (k : ℝ) - α| < 1 / (d : ℝ) →
      |(Erdos1184.f n k : ℝ) / (k : ℝ) - (1 - ρ α)| ≤ 1 / (m : ℝ)) →
  ∀ ρ : ℝ → ℝ, Erdos1184.IsDickman ρ → ∀ α : ℝ, 1 < α → ∀ n : ℕ → ℕ,
    Tendsto (fun k : ℕ => Real.log (n k) / Real.log k) atTop (𝓝 α) →
      Tendsto (fun k : ℕ => (Erdos1184.f (n k) k : ℝ) / k) atTop (𝓝 (1 - ρ α))

/-- Sequence-free uniform `(d, K)` Dickman-density core: for every Dickman function `ρ`, every
`α > 1`, and every `m ≥ 1`, there exist `d ≥ 1` and `K` such that for all `k ≥ K` and `n : ℕ`
with `|Real.log n / Real.log k - α| < 1 / d`, we have `|(f n k : ℝ) / k - (1 - ρ α)| ≤ 1 / m`. -/
def H2 : Prop :=
  ∀ ρ : ℝ → ℝ, Erdos1184.IsDickman ρ → ∀ α : ℝ, 1 < α → ∀ m : ℕ, 1 ≤ m →
    ∃ d K : ℕ, 1 ≤ d ∧ ∀ k : ℕ, K ≤ k → ∀ n : ℕ,
      |Real.log (n : ℝ) / Real.log (k : ℝ) - α| < 1 / (d : ℝ) →
      |(Erdos1184.f n k : ℝ) / (k : ℝ) - (1 - ρ α)| ≤ 1 / (m : ℝ)

theorem main : H1 → H2 → type_of% @Erdos1184.erdos_1184 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1184_erdos_1184_R1
