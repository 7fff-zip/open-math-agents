import Mathlib

/-!
# A255905: expansion of exp(Sum_{n >= 1} R(n,u) * x^n / n)

Source: https://oeis.org/A255905
Credit: @trnorga

A255905 is the triangle of coefficient polynomials of

  `exp (sum_{n >= 1} R n * x^n / n)`,

where `R n` is the n-th row polynomial of A086646,

  `R n = sum_{k = 0..n} binom(2 * n) (2 * k) * A000364 (n - k) * u^k`,

and `A000364` are the Euler (secant) numbers. This is exactly the arithmetic of the
MAPLE program in the entry (`R := proc (n, u) add(binomial(2*n, 2*k) * A000364(n-k)
* u^k, k = 0 .. n) end proc`, followed by the series of its exponential).

Peter Bala's conjecture (COMMENTS, Mar 10 2015): in that expansion the coefficient
polynomials in `u` are always integer polynomials. Below, `C n` is the coefficient of
`x^n`, defined through the equivalent recursion

  `n * C n = sum_{k = 1..n} R k * C (n - k)`,  `C 0 = 1`,

of the exponential formula, and `main` asserts that every coefficient of every `C n`
is an integer.

`A000364 n` is defined as the number of down-up alternating permutations of `2 * n`
letters, the standard combinatorial model for the secant numbers. The recursion above
reproduces the first 36 entries of A255905 (rows n = 0..6) exactly, and the secant
numbers were checked against the b-file of A000364 for n <= 20.

The entry also advertises generalizations (Euler-polynomial choices
`A n = k^(2 * n) * E (2 * n) (h / k)`, and `binom(m * n) (m * k)` in place of
`binom(2 * n) (2 * k)`); only the principal conjecture above is stated here.
-/

namespace OMA.S_oeis_a255905

open Polynomial

/-- `altList i l` is the down-up pattern test on the list `l` of values, starting at
position `i`: an even position must exceed the next value, an odd position must be
below it. -/
def altList : ℕ → List ℕ → Bool
  | _, [] => true
  | _, [_] => true
  | i, a :: b :: t => (if i % 2 = 0 then decide (b < a) else decide (a < b)) && altList (i + 1) (b :: t)

/-- A permutation of `Fin (2 * n)` is down-up alternating when its values satisfy
`s 0 > s 1 < s 2 > s 3 < ...`. -/
abbrev AltPerm (n : ℕ) (s : Equiv.Perm (Fin (2 * n))) : Prop :=
  altList 0 ((List.finRange (2 * n)).map fun i => (s i).val) = true

/-- The n-th Euler (secant) number A000364 (n): the number of down-up alternating
permutations of `2 * n` letters. -/
def secant (n : ℕ) : ℕ := (Finset.univ.filter (AltPerm n)).card

/-- The n-th row polynomial `R(n,u)` of A086646, as used in the entry. -/
noncomputable def R (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (Nat.choose (2 * n) (2 * k) : ℚ) *
      Polynomial.C (secant (n - k) : ℚ) * Polynomial.X ^ k

/-- `C n` is the coefficient of `x^n` in `exp (sum_{k >= 1} R k * x^k / k)`. -/
noncomputable def C (m : ℕ) : Polynomial ℚ :=
  match m with
  | 0 => 1
  | (n + 1) =>
      Polynomial.C (((n : ℚ) + 1)⁻¹) * ∑ j ∈ Finset.range (n + 1), R (j + 1) * C (n - j)
  termination_by m
  decreasing_by
    simp_wf

theorem main : ∀ n k : ℕ, ∃ z : ℤ, (C n).coeff k = (z : ℚ) := by
  sorry

end OMA.S_oeis_a255905
