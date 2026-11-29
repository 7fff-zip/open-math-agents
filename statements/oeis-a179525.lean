import Mathlib

/-!
# OEIS A179525: G.f. Sum_{n>=0} Product_{k=1..n} ((1+x)^k - 1)

Source: https://oeis.org/A179525
Credit: Sudharsan Rajendiran

A179525 has g.f. `A(x) = Sum_{n>=0} Product_{k=1..n} ((1+x)^k - 1)`. Peter Bala (May 16 2017) gave
two conjectural g.f.s:
`Sum_{n >= 0} 1/(1 + x)^(n+1) * Product_{k = 1..n} (1 - 1/(1 + x)^(2*k))` and
`Sum_{n >= 0} (1 + x)^(2*n+1) * Product_{k = 1..2*n} (1 - (1 + x)^k)`.
We state both as identities of formal power series over `ℤ`. (The entry also records Jelínek's
asymptotic conjecture, now proved by Hwang and Jin, and Gladkovskii's infinite continued fraction;
these are not stated here.)

Conventions: each summand of these infinite sums has `x`-adic order at least `n`
(each factor `(1+x)^k - 1`, `1 - (1+x)^(-2k)`, `1 - (1+x)^k` is divisible by `x`), so the
coefficient of `x^m` of each infinite sum equals that of its partial sum over `n ≤ m`; we state the
identities coefficientwise in this form. `u = Sum_i (-1)^i x^i` is the inverse `1/(1+x)`.
-/

namespace OMA.S_oeis_a179525

open PowerSeries

/-- The inverse of `1 + x`: `Sum_i (-1)^i x^i`. -/
noncomputable def u : PowerSeries ℤ := PowerSeries.mk fun i => (-1 : ℤ) ^ i

/-- `n`-th summand of the defining g.f.: `Product_{k=1..n} ((1+x)^k - 1)`. -/
noncomputable def T0 (n : ℕ) : PowerSeries ℤ := ∏ k ∈ Finset.Icc 1 n, ((1 + X) ^ k - 1)

/-- `n`-th summand of Bala's first conjectural g.f. -/
noncomputable def T1 (n : ℕ) : PowerSeries ℤ := u ^ (n + 1) * ∏ k ∈ Finset.Icc 1 n, (1 - u ^ (2 * k))

/-- `n`-th summand of Bala's second conjectural g.f. -/
noncomputable def T2 (n : ℕ) : PowerSeries ℤ :=
  (1 + X) ^ (2 * n + 1) * ∏ k ∈ Finset.Icc 1 (2 * n), (1 - (1 + X) ^ k)

/-- A179525(m): the coefficient of `x^m` in `Sum_{n>=0} T0 n` (only `n ≤ m` contribute). -/
noncomputable def a (m : ℕ) : ℤ := (∑ n ∈ Finset.range (m + 1), T0 n).coeff m

theorem main :
    ∀ m : ℕ, (∑ n ∈ Finset.range (m + 1), T1 n).coeff m = a m ∧
      (∑ n ∈ Finset.range (m + 1), T2 n).coeff m = a m := by
  sorry

end OMA.S_oeis_a179525
