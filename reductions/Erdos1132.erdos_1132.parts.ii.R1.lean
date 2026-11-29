import FormalConjectures.ErdosProblems.«1132»

-- Reduction Erdos1132.erdos_1132.parts.ii.R1 of Erdős Problem 1132 (Part ii)
-- Credit: @Oceanswave

/-!
# Countable-Intersection (`ae_all_iff`) Reduction of Erdős Problem 1132 (Part ii)

Reduces Erdős Problem 1132(ii) (`∀ᵐ t ∈ (-1, 1), ∀ ε > 0, ∃ᶠ n, (2/π - ε) log n ≤ L_n(t)`) into
two exact, lossless components via countable a.e. intersection (`MeasureTheory.ae_all_iff`):
1. `H1`: **Countable A.E.-Intersection & Reciprocal-Precision Bridge** — pulls `∀ m ≥ 1` and
   `∀ N : ℕ` outside `∀ᵐ t` via two applications of `MeasureTheory.ae_all_iff`, upgrades `1 / m`
   to arbitrary `ε > 0`, and converts `∀ N, ∃ n ≥ N` into `∃ᶠ n in atTop`.
2. `H2`: **Fixed-Precision Fixed-Cutoff A.E. Core** — eliminates `ε : ℝ` and `Filter.Frequently`
   inside `∀ᵐ t`: for every fixed `m ≥ 1` and `N : ℕ`, for almost every `t ∈ (-1, 1)`, there
   exists `n ≥ N` with `(2 / π - 1 / m) * log n ≤ L_n(t)`.
-/

namespace OMA.R_Erdos1132_erdos_1132_parts_ii_R1

open Filter MeasureTheory
open scoped Classical

/-- Countable a.e.-intersection and reciprocal-precision bridge: fixed-`m`, fixed-`N` a.e. lower
bounds on the Lebesgue function imply `Erdos1132.erdos_1132.parts.ii`. -/
def H1 : Prop :=
  (∀ x : ℕ → ℝ, (∀ k, x k ∈ Set.Icc (-1 : ℝ) 1) → Function.Injective x →
    ∀ m : ℕ, 1 ≤ m → ∀ N : ℕ,
      ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        ∃ n : ℕ, N ≤ n ∧
          (2 / Real.pi - 1 / (m : ℝ)) * Real.log (n : ℝ) ≤ Erdos1132.lebesgueFunction n x t) →
  ∀ x : ℕ → ℝ, (∀ k, x k ∈ Set.Icc (-1 : ℝ) 1) → Function.Injective x →
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
      ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
        (2 / Real.pi - ε) * Real.log n ≤ Erdos1132.lebesgueFunction n x t

/-- Fixed-precision fixed-cutoff a.e. core: for any injective node sequence `x` in `[-1, 1]`,
every `m ≥ 1`, and every `N : ℕ`, for almost every `t ∈ (-1, 1)` there exists `n ≥ N` with
`(2 / Real.pi - 1 / m) * Real.log n ≤ lebesgueFunction n x t`. -/
def H2 : Prop :=
  ∀ x : ℕ → ℝ, (∀ k, x k ∈ Set.Icc (-1 : ℝ) 1) → Function.Injective x →
    ∀ m : ℕ, 1 ≤ m → ∀ N : ℕ,
      ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        ∃ n : ℕ, N ≤ n ∧
          (2 / Real.pi - 1 / (m : ℝ)) * Real.log (n : ℝ) ≤ Erdos1132.lebesgueFunction n x t

theorem main : H1 → H2 → type_of% @Erdos1132.erdos_1132.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1132_erdos_1132_parts_ii_R1
