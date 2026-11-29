import Mathlib

/-!
# OEIS A168317: eigensequence of the triangle A168316

Source: https://oeis.org/A168317
Credit: Sudharsan Rajendiran

A168317 is the eigensequence of the triangle A168316, the square of the triangle A101688 (as
infinite lower triangular matrices). Gary W. Adamson conjectured (Nov 2009) that `a(n)/a(n-1)`
converges to `phi^2 = 2.6180339...`. We state:
`a(n+1)/a(n) → ((1 + √5)/2)^2`.

Conventions (from the entry's PARI program, Andrew Howroyd, Sep 2025): rows and columns are indexed
from `0`. A101688 is the 0/1 triangle `B(i, j) = 1` iff `(i+1)/2 ≤ j ≤ i` (natural division), and
A168316 is `T = B^2`, `T(i, j) = Σ_k B(i, k) B(k, j)`. The eigensequence is `a(0) = 1` and
`a(m+1) = Σ_{k=0..m} T(m, k) a(k)` (offset 0, data `1, 1, 1, 3, 6, 16, 39, ...`). The first `m + 1`
terms are built as a list by structural recursion.
-/

namespace OMA.S_oeis_a168317

/-- The triangle A101688: `B(i, j) = 1` iff `(i+1)/2 ≤ j ≤ i`. -/
def B (i j : ℕ) : ℕ :=
  if (i + 1) / 2 ≤ j ∧ j ≤ i then 1 else 0

/-- The triangle A168316 = A101688 squared. -/
def T (i j : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (i + 1), B i k * B k j

/-- The first `m + 1` terms of A168317. -/
def tab : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => tab m ++ [∑ k ∈ Finset.range (m + 1), T m k * (tab m).getD k 0]

/-- A168317(n). -/
def a (n : ℕ) : ℕ :=
  (tab n).getD n 0

theorem main :
    Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n) Filter.atTop
      (nhds (((1 + Real.sqrt 5) / 2) ^ 2)) := by
  sorry

end OMA.S_oeis_a168317
