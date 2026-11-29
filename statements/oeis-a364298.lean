import Mathlib

/-!
# OEIS A364298: square array T(n,k) = [x^k] 1/(1+x) P_k((1-x)/(1+x))^(-n), row supercongruences

Source: https://oeis.org/A364298
Credit: Sudharsan Rajendiran

A364298 (Peter Bala, Jul 2023) is the square array
`T(n,k) = [x^k] 1/(1 + x) * Legendre_P(k, (1 - x)/(1 + x))^(-n)` for `n ≥ 1`, `k ≥ 0`. The entry
recalls that the Apéry numbers satisfy the supercongruences 1) `u(m p^r) ≡ u(m p^(r-1)) (mod p^(3r))`
and 2) `u(m p^r - 1) ≡ u(m p^(r-1) - 1) (mod p^(3r))` for all primes `p ≥ 5` and all positive
integers `m` and `r`, and conjectures that each row sequence `k ↦ T(n,k)` (`n ≥ 1`) of the table
satisfies the same pair of supercongruences. We state both, for every row `n ≥ 1`, as a conjunction.
(The OEIS writes `n` for the multiplier in the congruences; here it is `m`, since `n` is the row.)

Conventions: everything is computed in `ℚ⟦X⟧`. `Legendre_P(k, t)` is the Legendre polynomial,
written via the standard explicit formula
`P_k(t) = Sum_{j=0..k} binomial(k,j)^2 ((t-1)/2)^(k-j) ((t+1)/2)^j` and evaluated at the power
series `t`. Inverses are power-series inverses (`(1 + X)` and `P_k(t)` here have constant
coefficient `1`, so they are genuine inverses). The entries are integers (data
`1, 1, 1, 1, 3, 19, ...`), but `T` is defined with values in `ℚ`; the congruence
`u ≡ v (mod p^(3r))` is stated as `u - v = p^(3r) z` for some integer `z`.
-/

namespace OMA.S_oeis_a364298

open PowerSeries

/-- The Legendre polynomial `P_k` evaluated at a power series `t`:
`Sum_{j=0..k} binomial(k,j)^2 ((t-1)/2)^(k-j) ((t+1)/2)^j`. -/
noncomputable def legP (k : ℕ) (t : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  ∑ j ∈ Finset.range (k + 1),
    C ((k.choose j : ℚ) ^ 2) * (C (1 / 2 : ℚ) * (t - 1)) ^ (k - j) * (C (1 / 2 : ℚ) * (t + 1)) ^ j

/-- A364298: `T(n,k) = [x^k] 1/(1 + x) * Legendre_P(k, (1 - x)/(1 + x))^(-n)`. -/
noncomputable def T (n k : ℕ) : ℚ :=
  PowerSeries.coeff k ((1 + X)⁻¹ * ((legP k ((1 - X) * (1 + X)⁻¹))⁻¹) ^ n)

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ m r : ℕ, 1 ≤ m → 1 ≤ r →
      (∃ z : ℤ, T n (m * p ^ r) - T n (m * p ^ (r - 1)) = (p : ℚ) ^ (3 * r) * z) ∧
      (∃ z : ℤ, T n (m * p ^ r - 1) - T n (m * p ^ (r - 1) - 1) = (p : ℚ) ^ (3 * r) * z) := by
  sorry

end OMA.S_oeis_a364298
