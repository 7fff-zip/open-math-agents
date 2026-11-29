import OMAStatements.S_oeis_a278665
import Mathlib

/-!
# OEIS A278665: Barker's conjectures for the x-axis, from the origin to the right edge of the 2D Rule 62: the conjectured package is inconsistent

The generating-function identity determines the sequence completely.  Comparing the
coefficients of `X ^ 0, …, X ^ 10` on both sides gives, one after the other,

  `a 0, …, a 10 = 1, 11, 11, 11, 11, 10011, 110011, 100011, 1000011, 10010011, 101110011`.

But the claimed recurrence at `n = 10` evaluates to `100110011` instead of `101110011`.
So the conjunction of the claims is false, whatever the sequence is.
-/

open OMA.S_oeis_a278665 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a278665.main) := by
  rintro ⟨hX, hgf⟩
  -- from here on the sequence is an arbitrary function `f`
  generalize a = f at hgf hX
  -- expand both polynomials into monomials
  have el : ∀ S : PowerSeries ℤ, S * (((1 - X) * (1 + X) * (1 - 10 * X) * (1 + X ^ 2))) =
      C (1 : ℤ) * (S * X ^ 0) + C (-10 : ℤ) * (S * X ^ 1) + C (-1 : ℤ) * (S * X ^ 4) + C (10 : ℤ) * (S * X ^ 5) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (((1 + X - 99 * X ^ 2 - 99 * X ^ 3 - 100 * X ^ 4 + 9900 * X ^ 5 + 10000 * X ^ 6 - 1000000 * X ^ 7 + 1000000 * X ^ 10 : PowerSeries ℤ)) : PowerSeries ℤ) =
      (X ^ 0 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 1 : PowerSeries ℤ) * C (1 : ℤ) + (X ^ 2 : PowerSeries ℤ) * C (-99 : ℤ) + (X ^ 3 : PowerSeries ℤ) * C (-99 : ℤ) + (X ^ 4 : PowerSeries ℤ) * C (-100 : ℤ) + (X ^ 5 : PowerSeries ℤ) * C (9900 : ℤ) + (X ^ 6 : PowerSeries ℤ) * C (10000 : ℤ) + (X ^ 7 : PowerSeries ℤ) * C (-1000000 : ℤ) + (X ^ 10 : PowerSeries ℤ) * C (1000000 : ℤ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er] at hgf
  -- read off the coefficients one at a time
  have v0 : f 0 = 1 := by
    have h := congrArg (coeff 0) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp at h
    first | omega
  have v1 : f 1 = 11 := by
    have h := congrArg (coeff 1) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v0] at h
    first | omega
  have v2 : f 2 = 11 := by
    have h := congrArg (coeff 2) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v1] at h
    first | omega
  have v3 : f 3 = 11 := by
    have h := congrArg (coeff 3) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v2] at h
    first | omega
  have v4 : f 4 = 11 := by
    have h := congrArg (coeff 4) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v0, v3] at h
    first | omega
  have v5 : f 5 = 10011 := by
    have h := congrArg (coeff 5) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v0, v1, v4] at h
    first | omega
  have v6 : f 6 = 110011 := by
    have h := congrArg (coeff 6) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v1, v2, v5] at h
    first | omega
  have v7 : f 7 = 100011 := by
    have h := congrArg (coeff 7) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v2, v3, v6] at h
    first | omega
  have v8 : f 8 = 1000011 := by
    have h := congrArg (coeff 8) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v3, v4, v7] at h
    first | omega
  have v9 : f 9 = 10010011 := by
    have h := congrArg (coeff 9) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v4, v5, v8] at h
    first | omega
  have v10 : f 10 = 101110011 := by
    have h := congrArg (coeff 10) hgf
    simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at h
    simp [v5, v6, v9] at h
    first | omega
  -- the claimed recurrence at `n = 10` contradicts these values
  have hr := hX 10 (by first | decide )
  norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] at hr
