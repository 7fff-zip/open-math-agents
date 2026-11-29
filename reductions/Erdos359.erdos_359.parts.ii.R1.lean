import FormalConjectures.ErdosProblems.«359»

-- Reduction Erdos359.erdos_359.parts.ii.R1 of Erdős Problem 359 (part ii)
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Power-Lifting & `rpow`-Free Reduction of Erdős Problem 359 (part ii)

Reduces Erdős Problem 359 part (ii)
(`∀ A, IsGoodFor A 1 → ∀ c > 0, Tendsto (fun k => (A k : ℝ) / k ^ (1 + c)) atTop (nhds 0)`)
into two exact, lossless components:
1. `H1`: **Reciprocal-Exponent Squeezing & `rpow`-Limit Bridge** — picks an integer `r ≥ 1` with
   `1 / r ≤ c / 2`, converts pure-`ℕ` bounds `(A k) ^ r ≤ k ^ (r + 1)` into
   `0 ≤ (A k : ℝ) / k ^ (1 + c) ≤ (k : ℝ) ^ (-(c / 2))`, and squeezes to `0` using
   `tendsto_rpow_neg_atTop`.
2. `H2`: **Pure-`ℕ` MacMahon-Sequence Power-Bound Core** — eliminates `c : ℝ`, `Real.rpow`,
   `Tendsto`, `nhds`, `ℝ`, and division completely: for every `A` satisfying `IsGoodFor A 1`
   and every `r ≥ 1`, eventually `(A k) ^ r ≤ k ^ (r + 1)`.
-/

namespace OMA.R_Erdos359_erdos_359_parts_ii_R1

open Filter

/-- Reciprocal-exponent squeezing and `rpow`-limit bridge: pure-`ℕ` power bounds `(A k) ^ r ≤ k ^ (r + 1)`
imply `Erdos359.erdos_359.parts.ii`. -/
def H1 : Prop :=
  (∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ r : ℕ, 1 ≤ r →
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (A k) ^ r ≤ k ^ (r + 1)) →
  ∀ (A : ℕ → ℕ), Erdos359.IsGoodFor A 1 → ∀ c : ℝ, 0 < c →
    atTop.Tendsto (fun k ↦ (A k : ℝ) / (k : ℝ) ^ (1 + c)) (nhds 0)

/-- Pure-`ℕ` MacMahon-sequence power-bound core: for every `A` satisfying `Erdos359.IsGoodFor A 1`
and every `r ≥ 1`, for all sufficiently large `k`, `(A k) ^ r ≤ k ^ (r + 1)`. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ r : ℕ, 1 ≤ r →
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (A k) ^ r ≤ k ^ (r + 1)

theorem main : H1 → H2 → type_of% @Erdos359.erdos_359.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos359_erdos_359_parts_ii_R1
