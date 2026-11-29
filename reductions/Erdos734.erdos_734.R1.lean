import FormalConjectures.ErdosProblems.«734»

-- Reduction Erdos734.erdos_734.R1 of Erdős Problem 734
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Quadratic & Bounded-Block-Size Reduction of Erdős Problem 734

Reduces Erdős Problem 734 (existence of non-trivial pairwise balanced designs `H` on `Fin n` with
at most `C * √n` blocks of every size `t`) into two exact, lossless components:
1. `H1`: **Pure-`ℕ` Square-Root & Empty-Size (`t ≥ n`) Bridge** — handles all block sizes `t ≥ n`
   automatically (since `∀ e ∈ H, e.card < n` makes `{e ∈ H | e.card = t}` empty), and lifts the
   pure-`ℕ` quadratic bound `({e ∈ H | e.card = t}.card)^2 ≤ K * n` for `t < n` to
   `card ≤ √(max K 1) * √n`.
2. `H2`: **Pure-`ℕ` Pairwise-Balanced-Design Multiplicity Core** — eliminates `ℝ`, `C`,
   `Real.sqrt`, `Filter.atTop`, and redundant block sizes `t ≥ n`.
-/

namespace OMA.R_Erdos734_erdos_734_R1

open Filter Asymptotics
open scoped Classical

/-- Pure-`ℕ` square-root and empty-size bridge: pure-`ℕ` quadratic bounds `card^2 ≤ K * n` for
block sizes `t < n` imply `Erdos734.erdos_734`. -/
def H1 : Prop :=
  (∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ, t < n →
        ({e ∈ H | e.card = t}.card) ^ 2 ≤ K * n) →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ,
        ({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt n

/-- Pure-`ℕ` pairwise-balanced-design multiplicity core: there exist `K, N : ℕ` such that for all
`n ≥ N`, there is a non-trivial pairwise balanced design `H` on `Fin n` with
`({e ∈ H | e.card = t}.card) ^ 2 ≤ K * n` for every `t < n`. -/
def H2 : Prop :=
  ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ, t < n →
        ({e ∈ H | e.card = t}.card) ^ 2 ≤ K * n

theorem main : H1 → H2 → type_of% @Erdos734.erdos_734 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos734_erdos_734_R1
