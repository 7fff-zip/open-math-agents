import Mathlib

/-!
# OEIS A262179 versus A202367

Source: https://oeis.org/A262179

Credit: @max-otc

Claim: A262179 equals A202367 up to sign, i.e. |A262179(n)| = A202367(n) for all n ≥ 1.
Conventions: offset 1. Put s = t^2 and g(s) = sum_k s^k/(2k+1)! = sinh t / t. Then (t/sinh t)^x = exp(-x log g), and
A262179(n) is the lcm of the denominators of the coefficients (in x) of the s^(n-1) term, taken as an unsigned natural number.
A202367(n) is the lcm of the denominators of the coefficients of Q_(n-1), where Q_0 = 1 and
Q_m(k) = sum_{i=1..k} i^2 Q_(m-1)(i). Q_m has degree 3m and is rebuilt by Lagrange interpolation at 0..3m.
Not stated here: the sign convention of the signed OEIS sequence (the claim is only up to sign).
-/

namespace OMA.S_oeis_a262179

/-- `g - 1` where `g(s) = sum s^k/(2k+1)!`, i.e. `sinh t / t` in the variable `s = t^2`. -/
noncomputable def u : PowerSeries ℚ :=
  PowerSeries.mk (fun k => 1 / ((2 * k + 1).factorial : ℚ)) - 1

/-- `-log g`, truncated at `j ≤ N` (exact for coefficients of index `≤ N`). -/
noncomputable def L (N : ℕ) : PowerSeries ℚ :=
  ∑ j ∈ Finset.Icc 1 N, PowerSeries.C (((-1 : ℚ) ^ j) / (j : ℚ)) * u ^ j

/-- Unsigned A262179: lcm of the denominators of the `x^m` coefficients of `[s^(n-1)] exp(x * L)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.range n).lcm
    (fun m => ((PowerSeries.coeff (n - 1) ((L (n - 1)) ^ m)) / (m.factorial : ℚ)).den)

/-- Values `Q_m(k)` from the recursion `Q_0 = 1`, `Q_(m+1)(k) = sum_{i=1..k} i^2 Q_m(i)`. -/
def q : ℕ → ℕ → ℚ
  | 0, _ => 1
  | m + 1, k => ∑ i ∈ Finset.Icc 1 k, ((i : ℚ) ^ 2) * q m i

/-- The polynomial `Q_m`, of degree `3m`, recovered by interpolation at `0..3m`. -/
noncomputable def Qpoly (m : ℕ) : Polynomial ℚ :=
  Lagrange.interpolate (Finset.range (3 * m + 1)) (fun k : ℕ => (k : ℚ)) (fun k => q m k)

/-- A202367(n): lcm of the denominators of the coefficients of `Q_(n-1)`. -/
noncomputable def A202367 (n : ℕ) : ℕ :=
  (Finset.range (3 * (n - 1) + 1)).lcm (fun j => ((Qpoly (n - 1)).coeff j).den)

theorem main : ∀ n : ℕ, 1 ≤ n → a n = A202367 n := by
  sorry

end OMA.S_oeis_a262179
