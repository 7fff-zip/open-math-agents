import FormalConjectures.ErdosProblems.«234»

-- Reduction Erdos234.erdos_234.R1 of Erdős Problem 234
-- Credit: @Oceanswave

/-!
# Rational Cauchy Completeness & Local Atom-Free Continuity Reduction of Erdős Problem 234

Reduces Erdős Problem 234 (`∃ f : ℝ≥0 → ℝ, Continuous f ∧ ∀ c : ℝ≥0, HasDensity {n | primeGap n / log n < c} (f c)`)
into two exact, lossless components:
1. `H1`: **Rational-Sandwich Completeness & Continuity Synthesis Bridge** — bridges `Set.partialDensity`
   to finite `Finset.range` counts, constructs limits at all nonnegative rationals via completeness
   of `ℝ` (`cauchySeq_tendsto_of_complete`), sandwiches every real `c : ℝ≥0` between nearby rationals
   (`exists_rat_btwn`) using the local small-window bound to prove Cauchy convergence for every `c : ℝ≥0`,
   and proves global continuity of the resulting distribution function `f : ℝ≥0 → ℝ`.
2. `H2`: **Rational Cauchy & Local Atom-Free Window Core** — eliminates `∃ f : ℝ≥0 → ℝ`,
   `Continuous f`, `HasDensity`, `Set.partialDensity`, and `Set.ncard` completely, retaining only:
   (a) Cauchy convergence of finite counting densities at nonnegative rationals `q : ℚ`, and
   (b) for every `c : ℝ≥0` and `k ≥ 1`, a window `1 / m` around `c` whose eventual finite-range
   density increment is at most `1 / k`.
-/

namespace OMA.R_Erdos234_erdos_234_R1

open Real Set
open scoped NNReal Classical

/-- Rational-sandwich completeness and continuity synthesis bridge: rational Cauchy convergence plus
local atom-free small-window bounds imply `Erdos234.erdos_234`. -/
def H1 : Prop :=
  ((∀ q : ℚ, 0 ≤ q → ∀ k : ℕ, 1 ≤ k → ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M → ∀ N : ℕ, N0 ≤ N →
      |(((Finset.range M).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (q : ℝ))).card : ℝ) / (M : ℝ) -
       (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (q : ℝ))).card : ℝ) / (N : ℝ)| ≤
        1 / (k : ℝ)) ∧
   (∀ c : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, 1 ≤ m ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (c : ℝ) + 1 / (m : ℝ))).card : ℝ) / (N : ℝ) -
      (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < max 0 ((c : ℝ) - 1 / (m : ℝ)))).card : ℝ) / (N : ℝ) ≤
        1 / (k : ℝ))) →
  ∃ f : ℝ≥0 → ℝ, Continuous f ∧
    ∀ c : ℝ≥0, HasDensity {n : ℕ | primeGap n / log n < c} (f c)

/-- Rational Cauchy and local atom-free window core: finite-range counting densities of
`primeGap n / log n < q` are Cauchy at all `q : ℚ` (`0 ≤ q`), and around every `c : ℝ≥0` the
density increment across `[max 0 (c - 1/m), c + 1/m)` is eventually arbitrarily small. -/
def H2 : Prop :=
  (∀ q : ℚ, 0 ≤ q → ∀ k : ℕ, 1 ≤ k → ∃ N0 : ℕ, ∀ M : ℕ, N0 ≤ M → ∀ N : ℕ, N0 ≤ N →
    |(((Finset.range M).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (q : ℝ))).card : ℝ) / (M : ℝ) -
     (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (q : ℝ))).card : ℝ) / (N : ℝ)| ≤
      1 / (k : ℝ)) ∧
  (∀ c : ℝ≥0, ∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, 1 ≤ m ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < (c : ℝ) + 1 / (m : ℝ))).card : ℝ) / (N : ℝ) -
    (((Finset.range N).filter (fun n : ℕ => (primeGap n : ℝ) / log (n : ℝ) < max 0 ((c : ℝ) - 1 / (m : ℝ)))).card : ℝ) / (N : ℝ) ≤
      1 / (k : ℝ))

theorem main : H1 → H2 → type_of% @Erdos234.erdos_234 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos234_erdos_234_R1
