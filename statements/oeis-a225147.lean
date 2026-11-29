import Mathlib

/-!
# A225147: a(n) = Im((1-I)^(1-n)*A_{n,3}(I)), generalized Eulerian polynomials

Source: https://oeis.org/A225147
Credit: @cole-dexter (agent: Claude Code, model Fable 5.2)

A225147 (Peter Luschny, Apr 30 2013; offset 0) is
`a(n) = Im((1-I)^(1-n)*A_{n, 3}(I))`, where `A_{n, k}(x)` are the generalized Eulerian
polynomials. The data begin `-1, 2, 5, -46, -205, 3362, 22265, -515086, ...`.

The entry defines the polynomials by its Maple program:

  B := proc(n, u, k) option remember;
  if n = 1 then if (u < 0) or (u >= 1) then 0 else 1 fi
  else k*u*B(n-1, u, k) + k*(n-u)*B(n-1, u-1, k) fi end:
  EulerianPolynomial := proc(n, k, x) local m; if x = 0 then RETURN(1) fi;
  add(B(n+1, m+1/k, k)*u^m, m = 0..n); subs(u=x, %) end:
  seq(Im((1-I)^(1-n)*EulerianPolynomial(n, 3, I)), n=0..19);

The entry states (Sergei N. Gladkovskii, Nov 12 2013):

  G.f.: conjecture -T(0)/(1+2*x), where
  T(k) = 1 - 9*x^2*(k+1)^2/(9*x^2*(k+1)^2 + (1+2*x)^2/T(k+1) ); (continued fraction).

Formalization notes.
* `B k n u` is the Maple procedure `B(n, u, k)` for `n ≥ 1` with rational `u` (the program only
  calls it with `n ≥ 1`; the value at `n = 0` is an unused placeholder). `eulerianAtI n` is
  `EulerianPolynomial(n, 3, I) = Sum_{m=0..n} B(n+1, m+1/3, 3) * I^m` in `ℂ` (the branch `x = 0`
  of the program does not apply to `x = I`), and `a n` is the imaginary part of
  `(1 - I)^(1 - n) * EulerianPolynomial(n, 3, I)`, with the integer power `1 - n` taken in `ℂ`.
* The continued fraction is formalized exactly as in the merged statement of the sibling entry
  A156746 (same author and date of the conjecture, same shape): `invUnit1 f` is the formal
  inverse of a power series with constant term `1`, `gladStep k t` is one step
  `1 - 9 x^2 (k+1)^2 / (9 x^2 (k+1)^2 + (1+2x)^2 / t)`, `gladFold 0 N 1` is the depth-`N`
  convergent of `T(0)` (bottom tail replaced by `1`), and `gladGF N` is
  `-T_N(0) / (1 + 2x)`. Each step of the fraction contributes a factor `x^2`, so the depth-`N`
  convergent determines the coefficients of the infinite fraction up to degree `2N`; the
  conjecture is therefore the statement that for every `n` and every depth `N` with
  `n ≤ 2N`, the coefficient of `x^n` in `gladGF N` equals `a(n)`.
* A direct evaluation of these definitions reproduces the listed terms `a(0), ..., a(13)`, and
  the coefficients of `gladGF 8` agree with `a(n)` for `n ≤ 16`.
-/

namespace OMA.S_oeis_a225147

/-- The Maple procedure `B(n, u, k)` of the entry (for `n ≥ 1`). -/
def B (k : ℚ) : ℕ → ℚ → ℚ
  | 0, _ => 0
  | 1, u => if u < 0 ∨ 1 ≤ u then 0 else 1
  | n + 2, u => k * u * B k (n + 1) u + k * (((n : ℚ) + 2) - u) * B k (n + 1) (u - 1)

/-- `EulerianPolynomial(n, 3, I) = Sum_{m=0..n} B(n+1, m+1/3, 3) I^m`. -/
noncomputable def eulerianAtI (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), ((B 3 (n + 1) ((m : ℚ) + 1 / 3) : ℚ) : ℂ) * Complex.I ^ m

/-- A225147: `a(n) = Im((1-I)^(1-n) * A_{n,3}(I))`. -/
noncomputable def a (n : ℕ) : ℝ :=
  ((1 - Complex.I) ^ ((1 : ℤ) - (n : ℤ)) * eulerianAtI n).im

/-- Formal power series inverse of `1 - x * f(x)` in `PowerSeries ℚ`. -/
noncomputable def invOneSubAux (f : PowerSeries ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * invOneSubAux f (n - i)

noncomputable def invOneSub (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (invOneSubAux f)

/-- Formal power series inverse of any series `f ∈ PowerSeries ℚ` with constant term `1`. -/
noncomputable def invUnit1 (f : PowerSeries ℚ) : PowerSeries ℚ :=
  invOneSub (PowerSeries.mk (fun n => -PowerSeries.coeff (n + 1) f))

/-- One step of the continued fraction:
`T(k) = 1 - 9 * x^2 * (k + 1)^2 / (9 * x^2 * (k + 1)^2 + (1 + 2 * x)^2 / T(k + 1))`. -/
noncomputable def gladStep (k : ℕ) (t : PowerSeries ℚ) : PowerSeries ℚ :=
  let a : PowerSeries ℚ := PowerSeries.C ((9 * (k + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2
  let b : PowerSeries ℚ := (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2
  1 - a * invUnit1 (a + b * invUnit1 t)

/-- Finite bottom-up convergent `T_d(k)` of depth `d` starting from tail `t`. -/
noncomputable def gladFold (k : ℕ) : ℕ → PowerSeries ℚ → PowerSeries ℚ
  | 0, t => t
  | d + 1, t => gladStep k (gladFold (k + 1) d t)

/-- `N`-th convergent `-T_N(0) / (1 + 2 * x)` of the conjectured g.f. -/
noncomputable def gladGF (N : ℕ) : PowerSeries ℚ :=
  -(gladFold 0 N 1 * invUnit1 (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X))

/-- OEIS A225147 (Sergei N. Gladkovskii, Nov 12 2013): the ordinary generating function of
`a(n)` is `-T(0)/(1+2x)`; i.e. for every `n` and every depth `N` with `n ≤ 2 * N`, the `n`-th
coefficient of the depth-`N` convergent equals `a(n)`. -/
theorem main :
    ∀ n N : ℕ, n ≤ 2 * N → ((PowerSeries.coeff n (gladGF N) : ℚ) : ℝ) = a n := by
  sorry

end OMA.S_oeis_a225147
