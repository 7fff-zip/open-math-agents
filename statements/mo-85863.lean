import Mathlib

/-!
# Nonnegativity of a family of q-binomial sums

Source: https://mathoverflow.net/questions/85863
Credit: Sudharsan Rajendiran

With `(q)_m = ∏_{j=1}^m (1 - q^j)` and the Gaussian binomials `[m, n]_q`, the question considers
`U_{n,k,t}(q) = ∑_{j=0}^n q^(j^2+(k+t)j) [n+k-j, k] ∑_m q^(m^2+(k+t)m) [2n+2k-j-m, j-m]
[n+k-j, m] [n-j, m] (q)_m` and asks for the expected nonnegativity of its coefficients when `t = k`.
We state: for all `n, k ≥ 0`, every coefficient of `U_{n,k,k}(q)` is nonnegative.

Conventions: polynomials in `q` are `Polynomial ℤ`. The Gaussian binomial `qbinom m n` is defined by
the q-Pascal rule `[m+1, n+1] = [m, n] + q^(n+1) [m, n+1]` with `[m, 0] = 1` and `[0, n+1] = 0`, so it
vanishes for `n > m`. The inner sum runs over `0 ≤ m ≤ j`: for `m > j` the factor `[2n+2k-j-m, j-m]`
is zero (negative lower index), so this is the full sum; all truncated subtractions below are then
genuine.
-/

namespace OMA.S_mo_85863

open Polynomial

/-- The Gaussian binomial coefficient `[m, n]_q`. -/
noncomputable def qbinom : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, n + 1 => qbinom m n + X ^ (n + 1) * qbinom m (n + 1)

/-- The q-Pochhammer symbol `(q)_m = ∏_{j=1}^m (1 - q^j)`. -/
noncomputable def qPoch (m : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.Icc 1 m, (1 - X ^ j)

/-- The polynomial `U_{n,k,t}(q)`. -/
noncomputable def U (n k t : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (n + 1), X ^ (j ^ 2 + (k + t) * j) * qbinom (n + k - j) k *
    ∑ m ∈ Finset.range (j + 1), X ^ (m ^ 2 + (k + t) * m) * qbinom (2 * n + 2 * k - j - m) (j - m) *
      qbinom (n + k - j) m * qbinom (n - j) m * qPoch m

theorem main : ∀ n k i : ℕ, 0 ≤ (U n k k).coeff i := by
  sorry

end OMA.S_mo_85863
