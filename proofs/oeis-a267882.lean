import OMAStatements.S_oeis_a267882
import Mathlib

/-!
# A267882: Total number of ON (black) cells after n iterations of the Rule 233 elementary cellular: the conjectured package is inconsistent

The generating-function identity determines the sequence completely.  Comparing the
coefficients of `X ^ 0, …, X ^ 5` on both sides gives, one after the other,

  `a 0, …, a 5 = 1, 1, 4, 10, 19, 30`.

But the claimed recurrence at `n = 5` evaluates to `31` instead of `30`.
So the conjunction of the claims is false, whatever the sequence is.
-/

open OMA.S_oeis_a267882 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267882.main) := by
  rintro ⟨hX, hgf, -⟩
  -- expand both polynomials into monomials
  have el : ∀ S : PowerSeries ℤ, S * ((1 - X) ^ 3) =
      C (1 : ℤ) * (S * X ^ 0) + C (-3 : ℤ) * (S * X ^ 1) + C (3 : ℤ) * (S * X ^ 2) + C (-1 : ℤ) * (S * X ^ 3) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : ((1 - 2 * X + 4 * X ^ 2 - X ^ 5) : PowerSeries ℤ) =
      (X ^ 0 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 1 : PowerSeries ℤ) * C (-2 : ℤ) + (X ^ 2 : PowerSeries ℤ) * C (4 : ℤ) + (X ^ 5 : PowerSeries ℤ) * C (-1 : ℤ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er] at hgf
  -- read off the coefficients one at a time
  have v0 : a 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hgf
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk] at h
    simp at h
    first | exact h
  have v1 : a 1 = 1 := by
    have h := congrArg (PowerSeries.coeff 1) hgf
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk] at h
    simp [v0] at h
    first | exact h | omega
  have v2 : a 2 = 4 := by
    have h := congrArg (PowerSeries.coeff 2) hgf
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk] at h
    simp [v0, v1] at h
    first | exact h | omega
  have v3 : a 3 = 10 := by
    have h := congrArg (PowerSeries.coeff 3) hgf
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk] at h
    simp [v0, v1, v2] at h
    first | exact h | omega
  have v4 : a 4 = 19 := by
    have h := congrArg (PowerSeries.coeff 4) hgf
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk] at h
    simp [v1, v2, v3] at h
    first | exact h | omega
  have v5 : a 5 = 30 := by
    have h := congrArg (PowerSeries.coeff 5) hgf
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk] at h
    simp [v2, v3, v4] at h
    first | exact h | omega
  -- the claimed recurrence at `n = 5` contradicts these values
  have hr := hX 5 (by first | decide )
  norm_num [v0, v1, v2, v3, v4, v5] at hr
