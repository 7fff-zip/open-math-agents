import Mathlib

/-!
# MathOverflow 29233: polynomials with presumably positive coefficients

Source: https://mathoverflow.net/questions/29233
Credit: Sudharsan Rajendiran

With the `q`-Pochhammer symbol `(x; q)_n = ∏_{j=1}^{n} (1 - q^{j-1} x)`, define
`P_n(q) = ∑_{r=1}^{n} q^{r^2} (q;q)_{3n-r} (q^3;q^3)_{r-1} / ((q;q)_r (q;q)_{2r-1} (q^3;q^3)_{n-r})`.
The asker shows that `P_n(q)` is a polynomial of degree `3n^2 - 1` and asks why its coefficients are
nonnegative (expected positivity, open in the thread). We state: for every `n ≥ 1`, all coefficients
of `P_n(q)` are nonnegative.

Conventions: everything is computed in the formal power series ring `ℚ⟦X⟧` (with `q = X`); each
denominator has constant term `1`, hence is invertible, and `⁻¹` is the power-series inverse. Since
`P_n(q)` is a polynomial, its power-series coefficients are its polynomial coefficients.
-/

namespace OMA.S_mo_29233

open PowerSeries

/-- The `q`-Pochhammer symbol `(q^s; q^s)_m = ∏_{j=1}^{m} (1 - q^{s j})` as a power series in `q = X`. -/
noncomputable def qPoch (s m : ℕ) : PowerSeries ℚ :=
  ∏ j ∈ Finset.range m, (1 - X ^ (s * (j + 1)))

/-- `P_n(q) = ∑_{r=1}^{n} q^{r^2} (q;q)_{3n-r} (q^3;q^3)_{r-1} / ((q;q)_r (q;q)_{2r-1} (q^3;q^3)_{n-r})`. -/
noncomputable def P (n : ℕ) : PowerSeries ℚ :=
  ∑ r ∈ Finset.Icc 1 n,
    X ^ (r ^ 2) * qPoch 1 (3 * n - r) * qPoch 3 (r - 1) *
      (qPoch 1 r * qPoch 1 (2 * r - 1) * qPoch 3 (n - r))⁻¹

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 0 ≤ coeff k (P n) := by
  sorry

end OMA.S_mo_29233
