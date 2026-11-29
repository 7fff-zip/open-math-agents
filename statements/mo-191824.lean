import Mathlib

/-!
# MathOverflow 191824: Coefficients of the product of (1 - x^F_k)

Source: https://mathoverflow.net/questions/191824
Credit: Sudharsan Rajendiran

Let `a(n)` be the coefficients of `∏ (1 - x^{F_k})` over the distinct Fibonacci numbers
`F_2 = 1, F_3 = 2, F_4 = 3, ...` (OEIS A093996; Ardila proved `a(n) ∈ {-1, 0, 1}`). The question asks:
is `a(F_n - 1)` always odd? We state that it is, for every `n ≥ 1`.

Conventions: `F_k` is `Nat.fib k` (`fib 1 = fib 2 = 1`); the product runs over `k ≥ 2` as in A093996
(the question writes the product from `i = 1`, which would repeat the factor `1 - x`; its coefficients
would then not lie in `{-1, 0, 1}`). The coefficient `a(m)` is computed from the finite product over
`2 ≤ k ≤ m + 2`, as `fib k > m` for `k > m + 2` and those factors do not change it.
-/

namespace OMA.S_mo_191824

/-- `a m`: the coefficient of `x^m` in `∏_{k ≥ 2} (1 - x^{F_k})` (A093996). -/
noncomputable def a (m : ℕ) : ℤ :=
  (∏ k ∈ Finset.Icc 2 (m + 2), (1 - Polynomial.X ^ Nat.fib k : Polynomial ℤ)).coeff m

theorem main :
    ∀ n : ℕ, 1 ≤ n → Odd (a (Nat.fib n - 1)) := by
  sorry

end OMA.S_mo_191824
