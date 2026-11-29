import Mathlib

/-!
# OEIS A359337: exponents of the maximal coefficient of a product of prime-exponent polynomials

Source: https://oeis.org/A359337
Credit: Sudharsan Rajendiran

Row `n` of A359337 (offset 0) gives the exponents of the powers of `x` at which the maximal
coefficient of `P_n(x) = x^2 (x^2 + x^3) (x^2 + x^3 + x^5) ... (x^2 + x^3 + x^5 + ... + x^prime(n))`
is attained. Stefano Spezia conjectured (2022) that, except for `n = 2, 5, 6`, the rows have length
`1`, i.e. the maximal coefficient of `P_n` is attained at exactly one exponent.

Conventions: `P_n = Prod_{k=1..n} Sum_{i=1..k} x^prime(i)` as a polynomial over `ℕ` (so `P_0 = 1`,
row `0` is `0`), with `prime(i)` written `Nat.nth Nat.Prime (i - 1)`, i.e. the product is over
`k ∈ range n` and the inner sum over `i ∈ range (k + 1)` of `X ^ Nat.nth Nat.Prime i`. Row length
`1` means: there is an exponent `e` whose coefficient is at least every coefficient, and any
exponent with the same coefficient equals `e`.
-/

namespace OMA.S_oeis_a359337

open Polynomial

/-- `P_n(x) = Prod_{k=1..n} (x^prime(1) + ... + x^prime(k))`. -/
noncomputable def P (n : ℕ) : ℕ[X] :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (k + 1), (X : ℕ[X]) ^ Nat.nth Nat.Prime i

theorem main :
    ∀ n : ℕ, n ≠ 2 → n ≠ 5 → n ≠ 6 →
      ∃ e : ℕ, (∀ j : ℕ, (P n).coeff j ≤ (P n).coeff e) ∧
        ∀ j : ℕ, (P n).coeff j = (P n).coeff e → j = e := by
  sorry

end OMA.S_oeis_a359337
