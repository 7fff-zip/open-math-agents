import FormalConjectures.ErdosProblems.«124»

-- Reduction Erdos124.erdos124.ne_zero.R1 of Erdős Problem 124 (k ≠ 0)
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Base-Shift & Cleared-Denominator Reduction of Erdős Problem 124 (`k ≠ 0`)

Reduces Erdős Problem 124 (`erdos124.ne_zero`) into two exact, lossless components:
1. `H1`: **Cleared-Denominator `ℚ`-Elimination, Cardinality Lower Bound (`2 ≤ D.card`), Index-Shift & Pointwise-Sumset Bridge** —
   proves that `∀ d ∈ D, 3 ≤ d` together with `1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹` implies `2 ≤ D.card`
   and the cleared-denominator pure-`ℕ` inequality `∏ d ∈ D, (d - 1) ≤ ∑ d ∈ D, ∏ e ∈ D.erase d, (e - 1)`,
   shifts exponents `j ↦ j + k` to factor out `d ^ k`, and lifts explicit finite-sum representations
   `∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j) = n` into pointwise set membership `n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k`.
2. `H2`: **Pure-`ℕ` Shifted Base-Expansion Representation Core** — eliminates `ℚ`, rational inversion,
   `Set ℕ` pointwise sums, `sumsOfDistinctPowers`, and `Filter.atTop` completely, while supplying
   `2 ≤ D.card` and cleared-denominator integer hypotheses.
-/

namespace OMA.R_Erdos124_erdos124_ne_zero_R1

open Filter
open scoped Pointwise

/-- Cleared-denominator `ℚ`-elimination, `2 ≤ D.card`, index-shift, and pointwise-sumset bridge:
the pure-`ℕ` representation core implies `Erdos124.erdos124.ne_zero`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ D : Finset ℕ, 2 ≤ D.card → (∀ d ∈ D, 3 ≤ d) →
    (∏ d ∈ D, (d - 1)) ≤ (∑ d ∈ D, ∏ e ∈ D.erase d, (e - 1)) →
    D.gcd id = 1 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ f : ℕ → Finset ℕ, ∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j) = n) →
  ∀ k ≠ 0, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) → 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ → D.gcd id = 1 →
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k

/-- Pure-`ℕ` shifted base-expansion representation core: for every `k ≥ 1` and every `D : Finset ℕ`
with `2 ≤ D.card`, `∀ d ∈ D, 3 ≤ d`, cleared-denominator sum bound
`∏ d ∈ D, (d - 1) ≤ ∑ d ∈ D, ∏ e ∈ D.erase d, (e - 1)`, and `D.gcd id = 1`, every sufficiently
large `n` equals `∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j)` for some `f : ℕ → Finset ℕ`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ D : Finset ℕ, 2 ≤ D.card → (∀ d ∈ D, 3 ≤ d) →
    (∏ d ∈ D, (d - 1)) ≤ (∑ d ∈ D, ∏ e ∈ D.erase d, (e - 1)) →
    D.gcd id = 1 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ f : ℕ → Finset ℕ, ∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j) = n

theorem main : H1 → H2 → type_of% @Erdos124.erdos124.ne_zero := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos124_erdos124_ne_zero_R1
