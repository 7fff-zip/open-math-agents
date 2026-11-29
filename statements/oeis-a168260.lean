import Mathlib

/-!
# OEIS A168260: triangle A168258 times the diagonalized eigensequence of A168258

Source: https://oeis.org/A168260
Credit: Sudharsan Rajendiran

A168260 is the triangle `M * Q` (as infinite lower triangular matrices), where `M` is the triangle
A168258 (= A101688 * A000012) and `Q` is the diagonal matrix whose diagonal is the eigensequence
A168259 of `M` prefaced with a `1`: `(1, 1, 2, 6, 14, ...)`. Gary W. Adamson conjectured
(Nov 2009) that the row sum ratios tend to `phi^2 = 2.6180339...`. We state: with `S(n)` the sum of
row `n`, `S(n+1)/S(n) → ((1 + √5)/2)^2`.

Conventions: rows and columns are indexed from `0`. A101688 is the 0/1 triangle `B(i, j) = 1` iff
`(i+1)/2 ≤ j ≤ i` (natural division); `M(i, j) = Σ_{j ≤ k ≤ i} B(i, k)` (A101688 times the lower
triangular all-ones matrix A000012). The diagonal of `Q` is `e(0) = 1`,
`e(m+1) = Σ_{k=0..m} M(m, k) e(k)` (giving `1, 1, 2, 6, 14, 38, ...`), so the triangle entry is
`M(i, j) e(j)`, which reproduces the data `1; 1, 1; 2, 2, 2; 2, 2, 4, 6; ...`. The first `m + 1`
values of `e` are built as a list by structural recursion.
-/

namespace OMA.S_oeis_a168260

/-- The triangle A101688: `B(i, j) = 1` iff `(i+1)/2 ≤ j ≤ i`. -/
def B (i j : ℕ) : ℕ :=
  if (i + 1) / 2 ≤ j ∧ j ≤ i then 1 else 0

/-- The triangle A168258 = A101688 * A000012. -/
def M (i j : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc j i, B i k

/-- The first `m + 1` entries of the diagonal of `Q`: `1, 1, 2, 6, 14, ...`. -/
def etab : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => etab m ++ [∑ k ∈ Finset.range (m + 1), M m k * (etab m).getD k 0]

/-- The diagonal entry `e(j)` of `Q`. -/
def e (j : ℕ) : ℕ :=
  (etab j).getD j 0

/-- The entry of A168260 in row `i`, column `j` (for `j ≤ i`). -/
def T (i j : ℕ) : ℕ :=
  M i j * e j

/-- The sum of row `n` of A168260. -/
def S (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), T n j

theorem main :
    Filter.Tendsto (fun n : ℕ => (S (n + 1) : ℝ) / S n) Filter.atTop
      (nhds (((1 + Real.sqrt 5) / 2) ^ 2)) := by
  sorry

end OMA.S_oeis_a168260
