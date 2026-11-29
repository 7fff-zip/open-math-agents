import Mathlib

/-!
# Bounding elementary symmetric polynomials away from zero

Source: https://mathoverflow.net/questions/476077
Credit: Sudharsan Rajendiran

Let `2 ≤ m ≤ n` and `x ∈ ℝ^n` (entries may be negative). Conjecture (asked on MathOverflow): if
`max_j x_j ≤ 1/(m-1)`, `e_1(x) = 1` and `e_k(x) ≥ 0` for `1 ≤ k ≤ m`, then
`e_k(x) ≥ binom(m-1, k)/(m-1)^k` for `1 ≤ k < m`.

Conventions: `x : Fin n → ℝ`; `e x k` is the `k`-th elementary symmetric polynomial, the sum over all
`k`-element subsets of `Fin n` of the product of the corresponding entries.
-/

namespace OMA.S_mo_476077

/-- The `k`-th elementary symmetric polynomial of the entries of `x`. -/
noncomputable def e {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, x i

theorem main :
    ∀ (m n : ℕ) (x : Fin n → ℝ), 2 ≤ m → m ≤ n →
      (∀ j, x j ≤ 1 / ((m : ℝ) - 1)) → e x 1 = 1 →
      (∀ k, 1 ≤ k → k ≤ m → 0 ≤ e x k) →
      ∀ k, 1 ≤ k → k < m → ((m - 1).choose k : ℝ) / ((m : ℝ) - 1) ^ k ≤ e x k := by
  sorry

end OMA.S_mo_476077
