import Mathlib

/-!
# OEIS A260913: coefficients in the asymptotic expansion of A059439

Source: https://oeis.org/A260913
Credit: Sudharsan Rajendiran

A059439 has g.f. `(1 - 1/Sum_{k>=0} k! x^k)^2`, and (Vaclav Kotesovec, Aug 2015)
`A059439(n) / (2 (n-1)!) ~ Sum_{k>=0} a(k)/n^k = 1 - 1/n - 1/n^2 + 1/n^3 + 30/n^4 + ...`;
A260913 lists the coefficients `a(k)` (offset 0). Kotesovec conjectured
`a(k) ~ k * k! / (4 (log 2)^(k+2))`.

Formalization conventions: A059439 is defined from its g.f. as a power series over `ℚ` (the inverse
exists since the constant coefficient is 1). The coefficients `a(k)` are characterized as the
coefficients of the asymptotic expansion: for every `K`,
`A059439(n)/(2 (n-1)!) - Sum_{k<K} a(k)/n^k = O(1/n^K)` as `n → ∞` (such coefficients are unique).
We state: any real sequence `c` with this property satisfies `c(k) ~ k * k! / (4 (log 2)^(k+2))`.
-/

namespace OMA.S_oeis_a260913

/-- A059439(n): the coefficient of `x^n` in `(1 - 1/Sum_{k>=0} k! x^k)^2`. -/
noncomputable def A059439 (n : ℕ) : ℚ :=
  PowerSeries.coeff n ((1 - (PowerSeries.mk fun k => (k.factorial : ℚ))⁻¹) ^ 2)

/-- `c` is the coefficient sequence of the asymptotic expansion
`A059439(n)/(2 (n-1)!) ~ Sum_{k>=0} c(k)/n^k`. -/
def IsExpansion (c : ℕ → ℝ) : Prop :=
  ∀ K : ℕ,
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (A059439 n : ℝ) / (2 * ((n - 1).factorial : ℝ)) -
        ∑ k ∈ Finset.range K, c k / (n : ℝ) ^ k)
      (fun n : ℕ => 1 / (n : ℝ) ^ K)

theorem main :
    ∀ c : ℕ → ℝ, IsExpansion c →
      Asymptotics.IsEquivalent Filter.atTop c
        (fun k : ℕ => (k : ℝ) * (k.factorial : ℝ) / (4 * Real.log 2 ^ (k + 2))) := by
  sorry

end OMA.S_oeis_a260913
