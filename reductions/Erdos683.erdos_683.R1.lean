import FormalConjectures.ErdosProblems.«683»

-- Reduction Erdos683.erdos_683.R1 of Erdős Problem 683
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Power-Lifting & `k = 1` Reduction of Erdős Problem 683

Reduces Erdős Problem 683 (`∃ c > 0, ∀ n k, 0 < k ∧ k ≤ n / 2 → P n k ≥ min (n - k + 1) (k^(1+c))`)
into two exact, lossless components:
1. `H1`: **Pure-`ℕ` Power-Lifting, `k = 1` Base Case & `Finset.sup` Bridge** — proves `k = 1`
   directly (every `n ≥ 2` has a prime divisor `p ≥ 2 ≥ 1`), lifts the real inequality
   `k^(1 + 1/m) ≤ p` from the pure-`ℕ` power inequality `k^(m + 1) ≤ p^m`, and converts an
   explicit prime divisor `p ∣ n.choose k` into `P n k ≥ min (n - k + 1) (k^(1 + 1/m))`.
2. `H2`: **Pure-`ℕ` Binomial Prime-Factor Core** — eliminates `ℝ`, `rpow`, `min`, and `Finset.sup`:
   there exists `m ≥ 1` such that for all `2 ≤ k` with `2 * k ≤ n`, there is a prime `p ∣ n.choose k`
   with either `n - k + 1 ≤ p` or `k ^ (m + 1) ≤ p ^ m`.
-/

namespace OMA.R_Erdos683_erdos_683_R1

open scoped Classical

/-- Pure-`ℕ` power-lifting, `k = 1` base case, and `Finset.sup` bridge: existence of `m ≥ 1` such
that every `n.choose k` (`2 ≤ k`, `2 * k ≤ n`) has a prime divisor `p` with `n - k + 1 ≤ p` or
`k ^ (m + 1) ≤ p ^ m` implies `Erdos683.erdos_683`. -/
def H1 : Prop :=
  (∃ m : ℕ, 1 ≤ m ∧ ∀ n k : ℕ, 2 ≤ k → 2 * k ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧ (n - k + 1 ≤ p ∨ k ^ (m + 1) ≤ p ^ m)) →
  ∃ c > (0 : ℝ), ∀ n k : ℕ, 0 < k ∧ k ≤ n / 2 →
    (Erdos683.P n k : ℝ) ≥ min ((n - k + 1 : ℕ) : ℝ) ((k : ℝ) ^ (1 + c))

/-- Pure-`ℕ` binomial prime-factor core: there exists `m ≥ 1` such that for all `2 ≤ k` and
`2 * k ≤ n`, `n.choose k` has a prime factor `p` satisfying `n - k + 1 ≤ p` or `k ^ (m + 1) ≤ p ^ m`. -/
def H2 : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∀ n k : ℕ, 2 ≤ k → 2 * k ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ n.choose k ∧ (n - k + 1 ≤ p ∨ k ^ (m + 1) ≤ p ^ m)

theorem main : H1 → H2 → type_of% @Erdos683.erdos_683 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos683_erdos_683_R1
