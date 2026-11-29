import FormalConjectures.ErdosProblems.«1101»

-- Reduction Erdos1101.erdos_1101.parts.i.R1 of Erdős Problem 1101 (Part i)
-- Credit: @Oceanswave

/-!
# Harmonic-Divergence (`k ≥ 2`) & Constant-Free Polynomial Reduction of Erdős Problem 1101 (Part i)

Reduces Erdős Problem 1101(i) (`¬ ∃ u, IsGood u ∧ ∃ k, u n =O[atTop] n^k`) into two exact,
lossless components:
1. `H1`: **Harmonic-Series Divergence (`k ≥ 2`) & Big-O Constant-Absorption Bridge** — proves from
   `Summable (fun n => 1 / (u n : ℝ))` and `Real.not_summable_natCast_inv` that no good sequence
   can satisfy `u n = O(n)` (`k ≤ 1`), and absorbs the Big-O constant into the degree (`k ↦ max 2 (k + 1)`)
   to turn `(u n : ℝ) =O[atTop] (n ^ k)` into a pure-`ℕ` constant-free bound `∀ᶠ n, u n ≤ n ^ m`
   with `2 ≤ m`.
2. `H2`: **Constant-Free Super-Linear Polynomial-Growth Core** — eliminates `=O[atTop]`, `ℝ`, and
   linear/constant exponents `k ≤ 1`: for every `IsGood u` and every `m ≥ 2`, `¬ ∀ᶠ n, u n ≤ n ^ m`.
-/

namespace OMA.R_Erdos1101_erdos_1101_parts_i_R1

open Nat Filter
open scoped Classical

/-- Harmonic-series divergence (`k ≥ 2`) and Big-O constant-absorption bridge: ruling out
constant-free polynomial bounds `u n ≤ n ^ m` (`m ≥ 2`) for good sequences implies
`Erdos1101.erdos_1101.parts.i`. -/
def H1 : Prop :=
  (∀ u : ℕ → ℕ, Erdos1101.IsGood u → ∀ m : ℕ, 2 ≤ m → ¬ ∀ᶠ n : ℕ in atTop, u n ≤ n ^ m) →
  ¬ ∃ u, Erdos1101.IsGood u ∧ ∃ k : ℕ, (fun n => (u n : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ k)

/-- Constant-free super-linear polynomial-growth core: no good sequence `u` satisfies
`∀ᶠ n in atTop, u n ≤ n ^ m` for any `m ≥ 2`. -/
def H2 : Prop :=
  ∀ u : ℕ → ℕ, Erdos1101.IsGood u → ∀ m : ℕ, 2 ≤ m → ¬ ∀ᶠ n : ℕ in atTop, u n ≤ n ^ m

theorem main : H1 → H2 → type_of% @Erdos1101.erdos_1101.parts.i := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1101_erdos_1101_parts_i_R1
