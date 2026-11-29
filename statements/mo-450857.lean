import Mathlib

/-!
# mo-450857: a multi-continued fraction for A112487
Source: https://mathoverflow.net/questions/450857 (Jul 16 2023)
Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)

The question lets a(n) be OEIS A112487, an integer sequence with exponential generating function
A(x) = exp(Integral (A(x) + A(x)^2) dx), A(0) = 1, and adds: however, the definition in the name of
the sequence is

  a(n) = Sum_{k=0..n} E2(n,k) 2^k,

where E2(n,k) is A340556, the second-order Eulerian numbers, with the recurrence

  E2(n,k) = k E2(n-1,k) + (2n-k) E2(n-1,k-1),   E2(0,0) = 1.

It lets b(n) be an integer sequence with generating function 1/G(0), where

  G(j) = (1 - (j+1) x / G(j+1)) / (1 + (j+1) x / G(j+1)),

and calls G(0) something which might be called a multi-continued fraction. It conjectures that
a(n) = b(n), and gives the PARI program

  b(n) = local(CF = 1 + x*O(x)); for(j = 0, n, CF = (1 - (n-j+1)*x/CF)/(1 + (n-j+1)*x/CF));
         polcoeff(1/CF, n, x)

Reading of the source:
* a(n) is defined by the formula that the question calls the definition in the name of the
  sequence, a(n) = Sum_{k=0..n} E2(n,k) 2^k. The description by the exponential generating
  function is not used and is not a hypothesis: the question presents both as descriptions of
  the same sequence A112487, and the sum is the one it calls the definition. That the two agree
  is not part of this statement.
* For E2 the question gives the recurrence and E2(0,0) = 1 only. The missing boundary values
  are those of A340556, which states the recurrence for n > 0 and 0 <= k <= n, E2(0,0) = 1, and
  the value 0 in all other cases. So E2(0,k) = 0 for k >= 1, and E2(n,0) = 0 for n >= 1 (what the
  recurrence gives at k = 0: the first term has the factor k = 0 and the second contains
  E2(n-1,-1) = 0); for n, k >= 1 the recurrence is used as written. The values are integers, so
  2n - k is an integer subtraction. The first rows are 1; 0, 1; 0, 1, 2; 0, 1, 8, 6, and a(n)
  starts 1, 2, 10, 82, 938.
* The recurrence for G has no initial condition, and a comment under the question says so; the
  author answers that G(0) is to be expanded level by level and points to the PARI program. So
  G(0) is read as the limit of finite truncations, exactly those of the program. `G m j` is the
  expression for G(j) in which the recurrence is applied m times (at the levels j, ..., j+m-1)
  and G(j+m) is replaced by 1; `G 0 j = 1`. The loop of the program computing b(n) starts with
  CF = 1 (the series 1, carrying a precision marker) and applies
  CF := (1 - c x/CF)/(1 + c x/CF) for c = n+1, n, ..., 1; its final value of CF is `G (n+1) 0`,
  and b(n) is the coefficient of x^n in 1/CF.
* b(n) is the coefficient of x^n of 1/G(0), read as the coefficient of x^n of the reciprocal of
  every truncation that is deep enough. Deep enough means depth m >= n+1 here: the depth used
  by the program for b(n), and every larger depth. `main` states a(n) = b(n) for each such
  depth, which contains the fact that this coefficient does not depend on the depth.
* All series are formal power series in x over the rationals, and a quotient p/q is written as
  p times the inverse of q. Three kinds of series are inverted: `G m (j+1)`, the denominator
  1 + (j+1) x / `G m (j+1)`, and `G m 0` in the final reciprocal. Each has constant coefficient 1
  (the truncations have constant coefficient 1 by induction), so every inverse is the true
  reciprocal of a power series.
* The claim a(n) = b(n) is stated for every n >= 0. The integer a(n) is cast to the rationals.
-/

namespace OMA.S_mo_450857

/-- The second-order Eulerian numbers of the question: `E2(0,0) = 1`,
`E2(n,k) = k E2(n-1,k) + (2n-k) E2(n-1,k-1)` for `n, k >= 1`, and `E2(n,k) = 0` at the other
boundary values (`n = 0 < k`, and `k = 0 < n`). -/
def E2 : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
      ((k : ℤ) + 1) * E2 n (k + 1) + (2 * ((n : ℤ) + 1) - ((k : ℤ) + 1)) * E2 n k

/-- `a(n) = Sum_{k=0..n} E2(n,k) 2^k`, the definition in the name of OEIS A112487. -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), E2 n k * 2 ^ k

/-- The truncated multi-continued fraction: `G m j` is the expression for `G(j)` obtained by
applying `G(j) = (1 - (j+1) x / G(j+1)) / (1 + (j+1) x / G(j+1))` at `m` levels and replacing
`G(j+m)` by `1`. -/
noncomputable def G : ℕ → ℕ → PowerSeries ℚ
  | 0, _ => 1
  | m + 1, j =>
      (1 - PowerSeries.C ((j : ℚ) + 1) * PowerSeries.X * (G m (j + 1))⁻¹) *
        (1 + PowerSeries.C ((j : ℚ) + 1) * PowerSeries.X * (G m (j + 1))⁻¹)⁻¹

/-- `a(n) = b(n)`: for every truncation depth `m >= n + 1`, the coefficient of `x^n` in the
reciprocal of the truncation `G m 0` is `a(n)`. -/
theorem main : ∀ n m : ℕ, n < m →
    (a n : ℚ) = PowerSeries.coeff n ((G m 0)⁻¹) := by
  sorry

end OMA.S_mo_450857
