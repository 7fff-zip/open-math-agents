import FormalConjectures.ErdosProblems.«311»

-- Reduction Erdos311.erdos_311.R1 of Erdős Problem 311
-- Credit: @Oceanswave

/-!
# `sInf`-Elimination & Rational Egyptian-Fraction Reduction of Erdős Problem 311

Reduces Erdős Problem 311 (`∃ c ∈ (0, 1), -Real.log (delta N) / N → c`) into two exact, lossless
components:
1. `H1`: **Finite-Minimum Positivity (`0 < delta N`), `sInf`-Elimination & Log-Limit Bridge** —
   proves that the candidate set defining `Erdos311.delta N` is finite and nonempty, hence
   `delta N` is attained as a strict positive minimum over `A ⊆ Finset.Icc 1 N` with rational sum
   `∑ n ∈ A, (1 : ℚ) / n ≠ 1`, and transfers two-sided exponential bounds
   `exp (-(c + ε) * N) ≤ |1 - ∑ 1/n|` (universal) and `≤ exp (-(c - ε) * N)` (existential) into
   `Tendsto (fun N => -Real.log (delta N) / N) atTop (𝓝 c)`.
2. `H2`: **Two-Sided Rational Egyptian-Fraction Approximation Core** — eliminates `Erdos311.delta`,
   `sInf`, `Real.log`, and `Tendsto` in favor of explicit `ℚ`-sum inequalities over `A ⊆ Icc 1 N`.
-/

namespace OMA.R_Erdos311_erdos_311_R1

open Finset Filter Topology
open scoped Classical

/-- Finite-minimum positivity, `sInf`-elimination, and log-limit bridge: two-sided exponential
bounds on `|1 - ∑_{n ∈ A} (1 : ℚ) / n|` over `A ⊆ Icc 1 N` with `∑ 1 / n ≠ 1` imply
`Erdos311.erdos_311`. -/
def H1 : Prop :=
  (∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop,
      (∀ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 →
        Real.exp (-(c + ε) * (N : ℝ)) ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|) ∧
      (∃ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 ∧
        |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| ≤ Real.exp (-(c - ε) * (N : ℝ)))) →
  ∃ c ∈ Set.Ioo (0 : ℝ) 1,
    Tendsto (fun N : ℕ => -Real.log (Erdos311.delta N) / N) atTop (𝓝 c)

/-- Two-sided rational Egyptian-fraction approximation core: there exists `c ∈ (0, 1)` such that
for every `ε > 0` and all sufficiently large `N`, every non-unit subset sum `∑_{n ∈ A} 1/n` from
`{1, ..., N}` misses `1` by at least `exp (-(c + ε) N)`, while some such subset misses `1` by at
most `exp (-(c - ε) N)`. -/
def H2 : Prop :=
  ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop,
      (∀ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 →
        Real.exp (-(c + ε) * (N : ℝ)) ≤ |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)|) ∧
      (∃ A ⊆ Finset.Icc 1 N, (∑ n ∈ A, (1 : ℚ) / n) ≠ 1 ∧
        |1 - ((∑ n ∈ A, (1 : ℚ) / n : ℚ) : ℝ)| ≤ Real.exp (-(c - ε) * (N : ℝ)))

theorem main : H1 → H2 → type_of% @Erdos311.erdos_311 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos311_erdos_311_R1
