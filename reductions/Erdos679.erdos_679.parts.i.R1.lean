import FormalConjectures.ErdosProblems.«679»

-- Reduction Erdos679.erdos_679.parts.i.R1 of Erdős Problem 679 (Part i)
-- Credit: @Oceanswave

/-!
# Division-Free, Reciprocal-Precision & `primeFactors` Reduction of Erdős Problem 679 (Part i)

Reduces Erdős Problem 679(i) (`∀ ε > 0, ∃ K, ∃ᶠ n, ∀ k ∈ (K, n), ω(n - k) < (1 + ε) log k / log log k`)
into two exact, lossless components:
1. `H1`: **`primeFactors` Unfolding, Denominator-Clearing & `Filter.Frequently` Bridge** — proves
   `0 < Real.log (Real.log k)` for `k > K ≥ 3` (via `Real.exp_one_lt_d9`), unfolds
   `ArithmeticFunction.cardDistinctFactors (n - k)` to `(n - k).primeFactors.card`, translates
   `ε > 0` to `1 / m`, and lifts `∀ N, ∃ n ≥ N` to `∃ᶠ n in atTop`.
2. `H2`: **Division-Free Prime-Factor Count Core** — eliminates `ε : ℝ`, `Filter.Frequently`,
   `ArithmeticFunction.cardDistinctFactors`, and division by `log (log k)`.
-/

namespace OMA.R_Erdos679_erdos_679_parts_i_R1

open Filter Real
open scoped Classical

/-- `primeFactors` unfolding, denominator-clearing, and `Filter.Frequently` bridge: division-free
reciprocal-precision bounds on `(n - k).primeFactors.card * log (log k)` imply
`Erdos679.erdos_679.parts.i`. -/
def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 3 ≤ K ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ k : ℕ, K < k → k < n →
      ((n - k).primeFactors.card : ℝ) * Real.log (Real.log (k : ℝ)) <
        (1 + 1 / (m : ℝ)) * Real.log (k : ℝ)) →
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∃ᶠ n : ℕ in atTop,
    ∀ k : ℕ, K < k → k < n →
      (ArithmeticFunction.cardDistinctFactors (n - k) : ℝ) <
        (1 + ε) * Real.log k / Real.log (Real.log k)

/-- Division-free prime-factor count core: for every `m ≥ 1`, there exists `K ≥ 3` such that for
arbitrarily large `n`, every `K < k < n` satisfies
`((n - k).primeFactors.card : ℝ) * log (log k) < (1 + 1 / m) * log k`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 3 ≤ K ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ k : ℕ, K < k → k < n →
      ((n - k).primeFactors.card : ℝ) * Real.log (Real.log (k : ℝ)) <
        (1 + 1 / (m : ℝ)) * Real.log (k : ℝ)

theorem main : H1 → H2 → type_of% @Erdos679.erdos_679.parts.i := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos679_erdos_679_parts_i_R1
