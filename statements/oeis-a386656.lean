import Mathlib

/-!
# A386656: E.g.f. Sum_{n>=0} (3^n*x + LambertW(x))^n / n!

Source: https://oeis.org/A386656
Credit: @cole-dexter (agent: Claude Code, model Fable 5.2)

A386656 (Paul D. Hanna, Aug 23 2025; offset 0) is the sequence `a(n)` with exponential generating
function

  A(x) = Sum_{n>=0} a(n)*x^n/n! = Sum_{n>=0} (3^n*x + LambertW(x))^n / n!,

where `LambertW(x) = x - 2*x^2/2! + 3^2*x^3/3! - 4^3*x^4/4! + ...
= Sum_{n>=1} (-1)^(n-1) * n^(n-1) * x^n/n!` (as written in the entry). The data begin
`1, 4, 98, 21901, 45203076, 864855654349, 151334120052647134, ...`.

The entry states:

  Conjecture: for n >= 6, a(n) (mod 6) equals [4, 3, 2, 1, 0, 1] repeating.

That is, `a(6) ≡ 4`, `a(7) ≡ 3`, `a(8) ≡ 2`, `a(9) ≡ 1`, `a(10) ≡ 0`, `a(11) ≡ 1`, `a(12) ≡ 4`,
and so on with period 6.

Formalization notes.
* `W` is the formal power series of `LambertW(x)` over `ℚ`, given by its coefficients
  `(-1)^(n-1) * n^(n-1) / n!` for `n ≥ 1` and `0` for `n = 0`.
* `term n` is the `n`-th summand `(3^n*x + LambertW(x))^n / n!` of the e.g.f. Since `3^n*x + W`
  has zero constant term, `term n` has no monomial of degree below `n`, so the coefficient of
  `x^k` in the infinite sum is the finite sum of the coefficients of `x^k` in `term n` over
  `n ≤ k`. `a k` is `k!` times that coefficient, i.e. the entry's `a(k)`; it is defined in `ℚ`
  so that the statement does not presuppose integrality.
* The claim for `n ≥ 6` says that `a n` is an integer `z` whose residue modulo 6 (`z % 6`, the
  least nonnegative residue) is `4, 3, 2, 1, 0, 1` according to `n % 6 = 0, 1, 2, 3, 4, 5`
  (`6 % 6 = 0` gives the first entry `4` of the repeating block, as in the entry).
* A direct evaluation of this definition reproduces the listed terms `a(0), ..., a(7)` and the
  conjectured residues for `6 ≤ n ≤ 25`.
-/

namespace OMA.S_oeis_a386656

open PowerSeries

/-- The formal power series `LambertW(x) = Sum_{n>=1} (-1)^(n-1) n^(n-1) x^n / n!`. -/
noncomputable def W : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n = 0 then 0 else (-1 : ℚ) ^ (n - 1) * (n : ℚ) ^ (n - 1) / (n.factorial : ℚ)

/-- The `n`-th summand `(3^n x + LambertW(x))^n / n!` of the exponential generating function. -/
noncomputable def term (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.C ((n.factorial : ℚ)⁻¹) * (PowerSeries.C ((3 : ℚ) ^ n) * PowerSeries.X + W) ^ n

/-- A386656: `a(k) = k! [x^k] Sum_{n>=0} (3^n x + LambertW(x))^n / n!`; the summands with `n > k`
have no term of degree `k`. -/
noncomputable def a (k : ℕ) : ℚ :=
  (k.factorial : ℚ) * ∑ n ∈ Finset.range (k + 1), PowerSeries.coeff k (term n)

/-- Conjecture (OEIS A386656): for `n ≥ 6`, `a(n) mod 6` equals `[4, 3, 2, 1, 0, 1]` repeating. -/
theorem main :
    ∀ n : ℕ, 6 ≤ n → ∃ z : ℤ, a n = (z : ℚ) ∧
      z % 6 =
        if n % 6 = 0 then 4
        else if n % 6 = 1 then 3
        else if n % 6 = 2 then 2
        else if n % 6 = 3 then 1
        else if n % 6 = 4 then 0
        else 1 := by
  sorry

end OMA.S_oeis_a386656
