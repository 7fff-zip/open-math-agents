import Mathlib

/-!
# OEIS A077602: Decimal expansion of lim M(n,1)/2^n for the Moebius polynomials

Source: https://oeis.org/A077602
Credit: Sudharsan Rajendiran

The Moebius polynomials (A074586) are `M(1,x) = 1` and, for `n > 1`,
`M(n,x) = 1 + ∑_{m=1}^{n-1} ⌊n/m⌋ x M(m,x)`. A077602 is the decimal expansion of
`lim M(n,1)/2^n`. The entry conjectures `M(n,1) ~ A077596(n) * sqrt(π n / 2)`, where A077596(n) is
the central (largest) coefficient of `M(n,x)`. We state this asymptotic conjecture.

Conventions: `coef n j` is the coefficient of `x^j` in `M(n,x)`, given by the recurrence
`coef n 0 = 1` (for `n ≥ 1`) and `coef n (j+1) = ∑_{m=1}^{n-1} ⌊n/m⌋ coef m j`
(A074586: `T(n,k) = ∑_{m=1}^{n-1} ⌊n/m⌋ T(m,k-1)`, `T(n,1) = 1`, with `T(n,k) = coef n (k-1)`).
`M(n,1) = ∑_{j<n} coef n j` (A074587; `M(n,x)` has degree `n-1`). A077596(n) is defined as in its
entry: the coefficient of `x^((n-1)/2)` for odd `n`, of `x^(n/2-1)` for even `n > 4`, and the
listed values `a(2) = 2`, `a(4) = 8`; uniformly this is `coef n ((n-1)/2)` (ℕ division) apart
from `n = 2, 4`. `~` is `Asymptotics.IsEquivalent` along `Filter.atTop`.
-/

namespace OMA.S_oeis_a077602

/-- `coef n j`: the coefficient of `x^j` in the Moebius polynomial `M(n,x)` (A074586). -/
def coef : ℕ → ℕ → ℕ
  | n, 0 => if 1 ≤ n then 1 else 0
  | n, j + 1 => ∑ m ∈ Finset.Ico 1 n, (n / m) * coef m j

/-- `M(n,1)`: the sum of the coefficients of the `n`-th Moebius polynomial (A074587). -/
def M1 (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, coef n j

/-- A077596(n): the central coefficient of the `n`-th Moebius polynomial. -/
def cen (n : ℕ) : ℕ := if n = 2 then 2 else if n = 4 then 8 else coef n ((n - 1) / 2)

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (M1 n : ℝ))
      (fun n : ℕ => (cen n : ℝ) * Real.sqrt (Real.pi * n / 2)) := by
  sorry

end OMA.S_oeis_a077602
