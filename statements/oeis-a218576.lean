import Mathlib

/-!
# OEIS A218576: exp of Sum x^n/n * Product (1 + x^(n k) (1 + x^k)^n)

Source: https://oeis.org/A218576
Credit: Sudharsan Rajendiran

A218576 has g.f. `A(x) = exp( Sum_{n>=1} x^n/n * Product_{k>=1} (1 + x^(n*k)*(1 + x^k)^n) )`.
Vaclav Kotesovec conjectured (Apr 2016) that `a(n) ~ c * d^n`, where `d = 1.3247179572447...` is
the real root of `d*(d^2-1) = 1` and `c = 43328430766.390...`. We state: there is a constant `c` with
`43328430766.390 ≤ c < 43328430766.391` (the truncated decimals) such that for the real root `d` of
`d^3 = d + 1`, `a(n)` is asymptotically equivalent to `c * d^n`.

Conventions: write `log A(x) = Σ_j l(j) x^j`. The coefficient `l(j)` only involves the terms
`n ≤ j` and the factors `k ≤ j` (every omitted factor is `1 + O(x^(j+1))` and every omitted term is
`O(x^(j+1))`), so `l(j)` is the coefficient of `x^j` in the polynomial
`Σ_{n=1..j} x^n/n * Π_{k=1..j} (1 + x^(n k)(1 + x^k)^n)` over `ℚ`. Then `A = exp(log A)` is
determined by `a(0) = 1` and `n a(n) = Σ_{k=1..n} k l(k) a(n-k)` (from `A' = (log A)' A`); the
terms are built as a list by structural recursion and reproduce the data `1, 1, 2, 4, 7, 14, ...`.
-/

namespace OMA.S_oeis_a218576

open Polynomial

/-- The coefficient of `x^j` in `log A(x)`. -/
noncomputable def l (j : ℕ) : ℚ :=
  (∑ n ∈ Finset.Icc 1 j, C ((n : ℚ)⁻¹) * X ^ n *
      ∏ k ∈ Finset.Icc 1 j, (1 + X ^ (n * k) * (1 + X ^ k) ^ n)).coeff j

/-- The first `n + 1` coefficients of `A(x)`. -/
noncomputable def atab : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => atab n ++
      [(∑ k ∈ Finset.Icc 1 (n + 1), (k : ℚ) * l k * (atab n).getD (n + 1 - k) 0) / (n + 1)]

/-- A218576(n). -/
noncomputable def a (n : ℕ) : ℚ :=
  (atab n).getD n 0

theorem main :
    ∃ c : ℝ, (43328430766.390 : ℝ) ≤ c ∧ c < 43328430766.391 ∧
      ∀ d : ℝ, d ^ 3 = d + 1 →
        Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => c * d ^ n) := by
  sorry

end OMA.S_oeis_a218576
