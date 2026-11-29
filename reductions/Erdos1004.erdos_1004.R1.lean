import FormalConjectures.ErdosProblems.«1004»

-- Reduction Erdos1004.erdos_1004.R1 of Erdős Problem 1004
-- Credit: @Oceanswave

/-!
# Dyadic-Scale Integer-Exponent Reduction of Erdős Problem 1004

Reduces Erdős Problem 1004 (existence of distinct-totient runs of length `⌊(log x)^c⌋` starting at
some `n ≤ x` for every real `c > 0`) into two exact, lossless components:
1. `H1`: **Dyadic-Scale & Integer-Exponent Bridge** — using downward monotonicity of
   `IsDistinctTotientRun n K` in `K`, polynomial-length runs `k ^ d` on dyadic thresholds `2 ^ k`
   for integer exponents `d ≥ 1` imply the full real-exponent continuous-threshold conjecture.
2. `H2`: **Pure-`ℕ` Dyadic Polynomial-Run Core** — for every integer `d ≥ 1`, for all sufficiently
   large `k`, there exists `n ≤ 2 ^ k` with `IsDistinctTotientRun n (k ^ d)`.
-/

namespace OMA.R_Erdos1004_erdos_1004_R1

open Filter
open scoped Classical

/-- Dyadic-scale and integer-exponent bridge: distinct-totient runs of length `k ^ d` starting at
some `n ≤ 2 ^ k` for all integer exponents `d ≥ 1` imply `Erdos1004.erdos_1004`. -/
def H1 : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ᶠ k : ℕ in atTop,
    ∃ n ≤ 2 ^ k, Erdos1004.IsDistinctTotientRun n (k ^ d)) →
  ∀ c > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
    ∃ n ≤ x, Erdos1004.IsDistinctTotientRun n ⌊(Real.log (x : ℝ)) ^ c⌋₊

/-- Pure-`ℕ` dyadic polynomial-run core: for every integer `d ≥ 1`, eventually in `k` there exists
`n ≤ 2 ^ k` such that `φ(n+1), …, φ(n + k^d)` are pairwise distinct. -/
def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ᶠ k : ℕ in atTop,
    ∃ n ≤ 2 ^ k, Erdos1004.IsDistinctTotientRun n (k ^ d)

theorem main : H1 → H2 → type_of% @Erdos1004.erdos_1004 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1004_erdos_1004_R1
