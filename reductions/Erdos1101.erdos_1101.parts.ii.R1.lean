import FormalConjectures.ErdosProblems.«1101»

-- Reduction Erdos1101.erdos_1101.parts.ii.R1 of Erdős Problem 1101 — ii
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-ℕ subexponential-growth reduction of Erdős Problem 1101 (ii)

For any strictly increasing sequence `u : ℕ → ℕ`:
1. The subexponential growth condition `(fun n => Real.log (u n : ℝ)) =o[atTop] (fun n => (n : ℝ))`
   is equivalent to the pure-`ℕ` power bound `∀ k ≥ 1, ∃ N, ∀ n ≥ N, (u n) ^ k ≤ 2 ^ n` (using
   `Real.log 2 < 1` so `k * Real.log (u n) ≤ n * Real.log 2 ≤ n`).
2. Replacing `StrictMono u` by `∀ n, u n < u (n + 1)` and `Summable (1 / u n)` by uniformly
   bounded finite partial sums eliminates `StrictMono`, `Summable`, `Real.log`, and `=o[atTop]`
   while keeping `Erdos1101.IsGood` losslessly intact.
-/

namespace OMA.R_Erdos1101_erdos_1101_parts_ii_R1

open Nat Filter

/-- Bridge: `u n ^ k ≤ 2 ^ n` logarithm bound, `summable_of_sum_range_le`, and adjacent-step
strict monotonicity reduce `Erdos1101.erdos_1101.parts.ii` to a log-free and `=o`-free statement. -/
def H1 : Prop :=
  (∃ u : ℕ → ℕ,
    (∀ n, u n < u (n + 1)) ∧
    (∀ i j, i ≠ j → Coprime (u i) (u j)) ∧
    (∃ C : ℝ, ∀ N : ℕ, ∑ i ∈ Finset.range N, 1 / (u i : ℝ) ≤ C) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
      ∀ k : ℕ, Erdos1101.A u k < x →
        (Erdos1101.A u (k + 1) : ℝ) - Erdos1101.A u k <
          (1 + 1 / (m : ℝ)) * (Erdos1101.t u x : ℝ) * (∏' i : ℕ, (1 - 1 / (u i : ℝ)))⁻¹) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (u n) ^ k ≤ 2 ^ n)) →
  ∃ u, Erdos1101.IsGood u ∧ (fun n => Real.log (u n : ℝ)) =o[atTop] (fun n => (n : ℝ))

/-- Open core: there exists a strictly increasing pairwise coprime sequence `u : ℕ → ℕ` with
bounded reciprocal partial sums, good sieve-gap control at `ε = 1 / m`, and pure-`ℕ`
subexponential growth `(u n) ^ k ≤ 2 ^ n`. -/
def H2 : Prop :=
  ∃ u : ℕ → ℕ,
    (∀ n, u n < u (n + 1)) ∧
    (∀ i j, i ≠ j → Coprime (u i) (u j)) ∧
    (∃ C : ℝ, ∀ N : ℕ, ∑ i ∈ Finset.range N, 1 / (u i : ℝ) ≤ C) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
      ∀ k : ℕ, Erdos1101.A u k < x →
        (Erdos1101.A u (k + 1) : ℝ) - Erdos1101.A u k <
          (1 + 1 / (m : ℝ)) * (Erdos1101.t u x : ℝ) * (∏' i : ℕ, (1 - 1 / (u i : ℝ)))⁻¹) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (u n) ^ k ≤ 2 ^ n)

theorem main : H1 → H2 → type_of% @Erdos1101.erdos_1101.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1101_erdos_1101_parts_ii_R1
