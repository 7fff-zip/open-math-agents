import Mathlib

/-!
# OEIS A262143: exp of a series built from Shanks's array c(n,k)

Source: https://oeis.org/A262143
Credit: Sudharsan Rajendiran

A262143 is the square array whose `n`-th row (`n ≥ 1`) has o.g.f.
`exp( Sum_{i >= 1} c(n,i) x^i / i )`, where `c(n,k)` (`n ≥ 1`, `k ≥ 0`) is Shanks's array of
generalized Euler and class numbers (A235605). The entry conjectures that all entries of the array
are integers, and more generally that for every `r = 0, 1, 2, ...` and every `n ≥ 1` the expansion of
`exp( Sum_{i >= 1} c(n,i+r) x^i / i )` has integer coefficients (the array is the case `r = 0`).
We state the general conjecture (which contains the case `r = 0`).

Conventions:
* Shanks's `c(a,n)` (`a ≥ 1`, `n ≥ 0`) is given, as in the Mathematica program of A235605, by
  `c(1,n) = 2 (2n)! L_1(2n+1) (2/π)^(2n+1)` and `c(a,n) = (2n)! L_a(2n+1) (2a/π)^(2n+1) / sqrt a` for
  `a > 1`, where `L_a(s) = Sum_{k >= 0} J(-a, 2k+1) / (2k+1)^s` with `J` the Jacobi symbol. Only
  `n ≥ 1` (so `s ≥ 3`, an absolutely convergent series) is used here. (Row 1 is the Euler numbers
  1, 1, 5, 61, 1385, ...; row 2 is 1, 3, 57, 2763, ...)
* The coefficients `e_m` of `exp( Sum_{i >= 1} s_i x^i )` with `s_i = c(n,i+r)/i` are described
  without the exponential by the equivalent log-derivative recursion `e_0 = 1`,
  `m e_m = Sum_{i=1}^{m} i s_i e_{m-i} = Sum_{i=1}^{m} c(n,i+r) e_{m-i}`.
-/

namespace OMA.S_oeis_a262143

/-- The Dirichlet series `L_a(s) = Sum_{k >= 0} J(-a, 2k+1) / (2k+1)^s` (Jacobi symbol `J`). -/
noncomputable def L (a s : ℕ) : ℝ :=
  ∑' k : ℕ, (jacobiSym (-(a : ℤ)) (2 * k + 1) : ℝ) / ((2 * k + 1 : ℝ)) ^ s

/-- Shanks's array `c(a,n)` (A235605), `a ≥ 1`, `n ≥ 0`. -/
noncomputable def c (a n : ℕ) : ℝ :=
  (if a = 1 then 2 else 1 / Real.sqrt a) * ((2 * n).factorial : ℝ) * L a (2 * n + 1) *
    (2 * a / Real.pi) ^ (2 * n + 1)

/-- `e r n m`: the coefficient of `x^m` in `exp( Sum_{i >= 1} c(n,i+r) x^i / i )`, via
`e_0 = 1` and `m e_m = Sum_{i=1}^{m} c(n,i+r) e_{m-i}`. -/
noncomputable def e (r n : ℕ) : ℕ → ℝ
  | m =>
    if h : m = 0 then 1
    else (1 / (m : ℝ)) * ∑ i : Fin m, c n (i.val + 1 + r) * e r n (m - 1 - i.val)
decreasing_by omega

/-- The entry of A262143 in row `n ≥ 1`, column `m ≥ 0` (the case `r = 0`). -/
noncomputable def T (n m : ℕ) : ℝ := e 0 n m

/-- Conjecture: for every `r ≥ 0` and `n ≥ 1`, all coefficients of
`exp( Sum_{i >= 1} c(n,i+r) x^i / i )` are integers (for `r = 0`: all entries of A262143 are
integers). -/
theorem main : ∀ r n m : ℕ, 1 ≤ n → ∃ z : ℤ, e r n m = z := by
  sorry

end OMA.S_oeis_a262143
