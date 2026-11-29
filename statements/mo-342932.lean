import Mathlib

/-!
# MathOverflow 342932: convergence of the power sums of a sequence

Source: https://mathoverflow.net/questions/342932
Credit: Sudharsan Rajendiran

Let `S` be a set of positive odd integers. The question asks to prove that there is a real
sequence `(x_n)` such that for every positive integer `k`, the series `∑ x_n^k` converges if
`k ∈ S` and diverges if `k ∉ S` (`S` may be infinite).

Conventions: the sequence is `x : ℕ → ℝ` (indexing from `0` instead of `1` is immaterial).
Convergence of a series means (possibly conditional) convergence of its partial sums
`∑_{n<N} x_n^k` to a real limit as `N → ∞`; it is not unconditional summability.
-/

namespace OMA.S_mo_342932

/-- The series `∑ x_n^k` converges: its partial sums tend to a real limit. -/
def SeriesConverges (x : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ L : ℝ, Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, x n ^ k) Filter.atTop (nhds L)

theorem main :
    ∀ S : Set ℕ, (∀ k ∈ S, 0 < k ∧ Odd k) →
      ∃ x : ℕ → ℝ, ∀ k : ℕ, 0 < k → (SeriesConverges x k ↔ k ∈ S) := by
  sorry

end OMA.S_mo_342932
