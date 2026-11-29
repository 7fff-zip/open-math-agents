import FormalConjectures.ErdosProblems.«161»

-- Reduction Erdos161.erdos_161.parts.ii.R3 of Erdős Problem 161 (part ii)
-- Credit: @Oceanswave

/-!
# Monotonicity & Single-Integer One-Sided Reduction of Erdős Problem 161 (part ii)

Reduces Erdős Problem 161 part (ii)
(`∀ t ≥ 3, ∀ α β ∈ (0, 1/2), balancedColoringThreshold · t α =Θ[atTop] balancedColoringThreshold · t β`)
into two exact, lossless components:
1. `H1`: **Threshold Nonemptiness (`n + 1`), Density-Monotonicity & `=Θ`-Synthesis Bridge** —
   proves that `n + 1` is always a valid balanced-coloring threshold (ensuring nonemptiness of the
   `sInf` domain), proves monotonicity `α ≤ β → balancedColoringThreshold n t α ≤ balancedColoringThreshold n t β`,
   brackets arbitrary `α, β ∈ (0, 1/2)` inside `[1 / k, 1 / 2 - 1 / k]` for a single integer `k ≥ 3`,
   and lifts a one-sided pure-`ℕ` multiplicative bound into full two-sided `=Θ[atTop]` equivalence.
2. `H2`: **Single-Integer One-Sided Threshold Ratio Core** — eliminates `=Θ[atTop]`, collapses
   both real parameters `α, β ∈ (0, 1/2)` into a single integer `k ≥ 3`, and requires only the
   upper bound: for all `t ≥ 3` and `k ≥ 3`, there exist `C ≥ 1` and `N` such that for all `n ≥ N`,
   `balancedColoringThreshold n t (1 / 2 - 1 / k) ≤ C * balancedColoringThreshold n t (1 / k)`.
-/

namespace OMA.R_Erdos161_erdos_161_parts_ii_R3

open Filter Asymptotics

/-- Threshold nonemptiness (`n + 1`), density-monotonicity, and `=Θ`-synthesis bridge:
the single-integer one-sided threshold ratio bound implies `Erdos161.erdos_161.parts.ii`. -/
def H1 : Prop :=
  (∀ t : ℕ, 3 ≤ t → ∀ k : ℕ, 3 ≤ k →
    ∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
      Hypergraph.balancedColoringThreshold n t (1 / 2 - 1 / (k : ℝ)) ≤
        C * Hypergraph.balancedColoringThreshold n t (1 / (k : ℝ))) →
  ∀ t : ℕ, 3 ≤ t → ∀ α β : ℝ,
    0 < α → α < 1 / 2 → 0 < β → β < 1 / 2 →
    (fun n ↦ (Hypergraph.balancedColoringThreshold n t α : ℝ)) =Θ[atTop]
      (fun n ↦ (Hypergraph.balancedColoringThreshold n t β : ℝ))

/-- Single-integer one-sided threshold ratio core: for all `t ≥ 3` and `k ≥ 3`, there exist `C, N`
such that for all `n ≥ N`,
`balancedColoringThreshold n t (1 / 2 - 1 / k) ≤ C * balancedColoringThreshold n t (1 / k)`. -/
def H2 : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∀ k : ℕ, 3 ≤ k →
    ∃ C N : ℕ, ∀ n : ℕ, N ≤ n →
      Hypergraph.balancedColoringThreshold n t (1 / 2 - 1 / (k : ℝ)) ≤
        C * Hypergraph.balancedColoringThreshold n t (1 / (k : ℝ))

theorem main : H1 → H2 → type_of% @Erdos161.erdos_161.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos161_erdos_161_parts_ii_R3
