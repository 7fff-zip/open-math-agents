import Mathlib

/-!
# A177431: square roots of the least increasing squares with an integral exponential

Source: https://oeis.org/A177431

Name (from the entry): a(n) = sqrt(A177430(n)) where A177430 is the least monotonically
increasing logarithmic derivative consisting of only squares.

Data (from the entry, offset 1): 1, 3, 4, 5, 6, 12, 13, 15, 22, 28, 32, 34, 38, 39, 51, ...

Example (from the entry): L(x) = x + 9*x^2/2 + 16*x^3/3 + 25*x^4/4 + ... + a(n)^2*x^n/n + ...
and exp(L(x)) = 1 + x + 5*x^2 + 10*x^3 + 24*x^4 + 51*x^5 + ... has integer coefficients.

Conjecture (Paul D. Hanna, Sep 06 2010, comment in the entry):
Conjecture: the series exp(Sum_{n>=1} a(n)^m*x^n/n) consists entirely of integer
coefficients only when m is a nonnegative even integer.

Formalization notes.
* `expLog b` is the formal power series exp(Sum_{n>=1} b(n)*x^n/n) over `ℚ`: the series
  Sum_{n>=1} b(n)*x^n/n (constant coefficient 0) is substituted into `PowerSeries.exp ℚ` with
  `PowerSeries.subst`, as in statements/oeis-a028342.lean. The value `b 0` is not used.
* The sequence (offset 1) is defined by the greedy rule of the PARI program in the entry:
  a(1) = 1, and for n >= 2, a(n) is the least m > a(n-1) such that the coefficient of x^n in
  exp(Sum_{k=1}^{n-1} a(k)^2*x^k/k + m^2*x^n/n) is an integer. The coefficient of x^n only
  depends on the first n terms, so this is the least monotonically increasing sequence of
  squares a(n)^2 whose exponential has integer coefficients, built term by term. In Lean
  `a 0 = 0` is an auxiliary value (not a term of the entry) so that `a 1 = 1` comes out of the
  same rule (the coefficient of x^1 is m^2, and the least m > 0 is 1). The PARI program
  searches m in (a(n-1), 3*a(n-1)]; here the search is unbounded (`sInf`). This definition
  reproduces the data of the entry.
* The exponent m ranges over the integers (for m < 0, a(n)^m = 1/a(n)^(-m) in `ℚ`). The
  series consists entirely of integer coefficients means: every coefficient is the image of
  an integer. The conjecture says this happens only when m is a nonnegative even integer,
  i.e. integrality of all coefficients implies 0 <= m and m even; this is what `main` states.
-/

namespace OMA.S_oeis_a177431

open PowerSeries

/-- exp(Sum_{n>=1} b(n)*x^n/n) as a formal power series over `ℚ`. -/
noncomputable def expLog (b : ℕ → ℚ) : ℚ⟦X⟧ :=
  (exp ℚ).subst (mk fun n => if n = 0 then (0 : ℚ) else b n / n)

/-- A177431 (offset 1), by the greedy rule of the PARI program; `a 0 = 0` is auxiliary.
`a (n + 1)` is the least `m > a n` such that the coefficient of x^(n+1) in
exp(Sum_{k=1}^{n} a(k)^2*x^k/k + m^2*x^(n+1)/(n+1)) is an integer. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => sInf {m : ℕ | a n < m ∧ ∃ z : ℤ, coeff (n + 1) (expLog fun k =>
      if h : k ≤ n then ((a k : ℚ)) ^ 2 else if k = n + 1 then (m : ℚ) ^ 2 else 0) = z}
decreasing_by all_goals omega

/-- Hanna's conjecture: if exp(Sum_{n>=1} a(n)^m*x^n/n) has only integer coefficients
(m an integer), then m is a nonnegative even integer. -/
theorem main : ∀ m : ℤ, (∀ k : ℕ, ∃ z : ℤ, coeff k (expLog fun n => ((a n : ℚ)) ^ m) = z) →
    0 ≤ m ∧ Even m := by
  sorry

end OMA.S_oeis_a177431
