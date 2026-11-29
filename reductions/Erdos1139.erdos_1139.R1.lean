import FormalConjectures.ErdosProblems.«1139»

-- Reduction Erdos1139.erdos_1139.R1 of Erdős Problem 1139
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Consecutive `Ω ≥ 3` run-length reduction of Erdős Problem 1139

Let `u = Nat.nth (fun n => 0 < n ∧ Ω n ≤ 2)`. Because `u` is strictly increasing with `u 0 = 1`,
we have `k + 1 ≤ u k`, so any run `a + 1, ..., a + L` of consecutive integers all having `Ω ≥ 3`
forces a gap `u (k + 1) - u k ≥ L + 1` at the largest index `k` with `u k ≤ a`. Bounding
`Real.log (k + 1) ≤ Real.log a ≤ 2 * Nat.log 2 a` (for `a ≥ 4`) eliminates `Nat.nth`, `EReal`,
`Filter.limsup`, `Real.log`, and `ℝ` completely.
-/

namespace OMA.R_Erdos1139_erdos_1139_R1

open Filter
open scoped ArithmeticFunction.Omega

/-- Bridge: `Nat.nth` gap-bracketing via `Nat.findGreatest` and `Real.log (k + 1) ≤ 2 * Nat.log 2 a`
reduce `limsup (u (k+1) - u k) / log (k+1) = ⊤` to arbitrarily long consecutive runs of integers
with `Ω ≥ 3` of length `≥ M * Nat.log 2 a`. -/
def H1 : Prop :=
  (∀ M N : ℕ, ∃ a L : ℕ, N ≤ a ∧ M * Nat.log 2 a ≤ L ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ L → 3 ≤ Ω (a + j)) →
  letI u := Nat.nth (fun n ↦ 0 < n ∧ Ω n ≤ 2)
  atTop.limsup (fun k : ℕ ↦ (((u (k + 1) : ℝ) - (u k : ℝ)) / Real.log (↑k + 1) : EReal)) = ⊤

/-- Open core: for all `M, N : ℕ`, there exist `a ≥ N` and `L ≥ M * Nat.log 2 a` such that every
integer `a + j` (`1 ≤ j ≤ L`) has at least 3 prime factors counted with multiplicity (`3 ≤ Ω (a + j)`). -/
def H2 : Prop :=
  ∀ M N : ℕ, ∃ a L : ℕ, N ≤ a ∧ M * Nat.log 2 a ≤ L ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ L → 3 ≤ Ω (a + j)

theorem main : H1 → H2 → type_of% @Erdos1139.erdos_1139 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1139_erdos_1139_R1
