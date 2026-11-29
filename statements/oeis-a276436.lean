import Mathlib

/-!
# OEIS A276436: Coefficients of f(x) = (x + (x + (x + (x + ...)^5)^4)^3)^2)^1

Source: https://oeis.org/A276436
Credit: Sudharsan Rajendiran

A276436, offset 0, lists the coefficients of the power series `f(x)`, the limit of the polynomials
`f_1 = x`, `f_2 = x + x^2`, `f_3 = x + (x + x^3)^2`, `f_4 = x + (x + (x + x^4)^3)^2`, ... ; the entry
notes that `f_N` gives `N(N-1)/2` correct terms. The entry conjectures: (1) the sequence has no
zeros except `a(0)`, `a(3)`, `a(5)`, `a(8)`; (2) it is asymptotically monotonic; (3) the ratios
`a(n+1)/a(n)` converge to a constant `c` with `1 < c < 1.4`. We state the conjunction.

Conventions: `f_N` is built from the inside out: start with `x^N`, then for `j = N-1, N-2, ..., 1`
replace the current polynomial `p` by `(x + p)^j`. We take `a(n)` to be the coefficient of `x^n` in
`f_(n+1)`, which is correct since `f_(n+1)` gives `n(n+1)/2 ≥ n + 1` correct terms (for `n ≥ 1`;
`a(0) = 0` in every `f_N`). Asymptotically monotonic is read as eventually nondecreasing:
`a(n) ≤ a(n+1)` for all large `n`.
-/

namespace OMA.S_oeis_a276436

open Polynomial

/-- After `i` steps of the construction of `f_N`: `step N 0 = x^N`,
`step N (i+1) = (x + step N i)^(N - 1 - i)`. -/
noncomputable def step (N : ℕ) : ℕ → ℤ[X]
  | 0 => X ^ N
  | i + 1 => (X + step N i) ^ (N - 1 - i)

/-- The polynomial `f_N = x + (x + ( ... (x + x^N)^(N-1) ... )^3)^2`. -/
noncomputable def f (N : ℕ) : ℤ[X] := step N (N - 1)

/-- A276436(n): the coefficient of `x^n` in `f_(n+1)`. -/
noncomputable def a (n : ℕ) : ℤ := (f (n + 1)).coeff n

theorem main :
    (∀ n : ℕ, a n = 0 ↔ n = 0 ∨ n = 3 ∨ n = 5 ∨ n = 8) ∧
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → a n ≤ a (n + 1)) ∧
    (∃ c : ℝ, 1 < c ∧ c < 1.4 ∧
      Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop (nhds c)) := by
  sorry

end OMA.S_oeis_a276436
