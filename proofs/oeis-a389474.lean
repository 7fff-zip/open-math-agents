import OMAStatements.S_oeis_a389474
import Mathlib

/-!
OEIS A389474, conjecture (3): [x^n] A(x)^2 ≡ 0 (mod 9) for n > 3.

Write `B = x^2 + 2x^3 + 2A^2` and `A = x + x^2 A₂`. Then `A(B) = B + B^2 Q` with `Q = A₂(B)`, so the
functional equation `A(B) = 3A^2` gives `A^2 = x^2 + 2x^3 + B^2 Q`, hence
`B = 3(x^2 + 2x^3) + 2 B^2 Q`. Modulo 3 this reads `B (1 - 2 B Q) = 0`, and `1 - 2BQ` is a unit
(constant term 1), so `B ≡ 0 (mod 3)`. Then `B^2 ≡ 0 (mod 9)` and `A^2 ≡ x^2 + 2x^3 (mod 9)`.
-/

namespace V34A389474

open PowerSeries

theorem main' (A : PowerSeries ℤ) (h0 : constantCoeff A = 0) (h1 : coeff 1 A = 1)
    (h : subst (X ^ 2 + 2 * X ^ 3 + 2 * A ^ 2 : PowerSeries ℤ) A = 3 * A ^ 2)
    (n : ℕ) (hn : 3 < n) : (9 : ℤ) ∣ coeff n (A ^ 2) := by
  obtain ⟨B, hBdef⟩ : ∃ B : PowerSeries ℤ, B = X ^ 2 + 2 * X ^ 3 + 2 * A ^ 2 := ⟨_, rfl⟩
  rw [← hBdef] at h
  have hB0 : constantCoeff B = 0 := by
    rw [hBdef]
    simp [h0]
  have hsB : HasSubst B := HasSubst.of_constantCoeff_zero' hB0
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : PowerSeries ℤ, A = X + X ^ 2 * A₂ := by
    refine ⟨mk fun k => coeff (k + 2) A, ?_⟩
    ext k
    rw [map_add, coeff_X_pow_mul', coeff_X]
    rcases k with _ | _ | k
    · rw [coeff_zero_eq_constantCoeff_apply, h0]
      simp
    · rw [h1]
      simp
    · simp
  have hsubA : (subst B A : PowerSeries ℤ) = B + B ^ 2 * (subst B A₂ : PowerSeries ℤ) := by
    conv_lhs => rw [hA₂]
    rw [subst_add hsB, subst_mul hsB, subst_pow hsB, subst_X hsB]
  obtain ⟨Q, hQ⟩ : ∃ Q : PowerSeries ℤ, (subst B A₂ : PowerSeries ℤ) = Q := ⟨_, rfl⟩
  have heq : B + B ^ 2 * Q = 3 * A ^ 2 := by
    rw [← hQ, ← hsubA]
    exact h
  have hA2 : A ^ 2 = X ^ 2 + 2 * X ^ 3 + B ^ 2 * Q := by
    linear_combination hBdef - heq
  have hBeq : B = 3 * (X ^ 2 + 2 * X ^ 3) + 2 * B ^ 2 * Q := by
    linear_combination hBdef + 2 * hA2
  have hmod : ∀ k, (3 : ℤ) ∣ coeff k B := by
    have h3 : (3 : PowerSeries (ZMod 3)) = 0 := by
      rw [show (3 : PowerSeries (ZMod 3)) = C (3 : ZMod 3) from (map_ofNat C 3).symm]
      rw [show (3 : ZMod 3) = 0 from rfl, map_zero]
    have e1 := congrArg (map (Int.castRingHom (ZMod 3))) hBeq
    simp only [map_add, map_mul, map_pow, map_ofNat] at e1
    rw [h3, zero_mul, zero_add] at e1
    have e2 : map (Int.castRingHom (ZMod 3)) B *
        (1 - 2 * map (Int.castRingHom (ZMod 3)) B * map (Int.castRingHom (ZMod 3)) Q) = 0 := by
      linear_combination e1
    have hc : constantCoeff (map (Int.castRingHom (ZMod 3)) B) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hB0,
        map_zero]
    have hu : IsUnit (1 - 2 * map (Int.castRingHom (ZMod 3)) B *
        map (Int.castRingHom (ZMod 3)) Q) := by
      rw [isUnit_iff_constantCoeff]
      simp [hc]
    have e3 := (IsUnit.mul_left_eq_zero hu).1 e2
    intro k
    have e4 := congrArg (coeff k) e3
    rw [coeff_map, map_zero] at e4
    have e5 : ((coeff k B : ℤ) : ZMod 3) = 0 := by simpa using e4
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (coeff k B) 3).1 e5
  obtain ⟨B', hB'⟩ : ∃ B' : PowerSeries ℤ, B = C (3 : ℤ) * B' := by
    refine ⟨mk fun k => coeff k B / 3, ?_⟩
    ext k
    rw [coeff_C_mul, coeff_mk, Int.mul_ediv_cancel' (hmod k)]
  have hfin : A ^ 2 = X ^ 2 + X ^ 3 + X ^ 3 + C (9 : ℤ) * (B' ^ 2 * Q) := by
    rw [hA2, hB', show (C (9 : ℤ) : PowerSeries ℤ) = 9 from map_ofNat C 9,
      show (C (3 : ℤ) : PowerSeries ℤ) = 3 from map_ofNat C 3]
    ring
  have e2 : coeff n (X ^ 2 : PowerSeries ℤ) = 0 := by rw [coeff_X_pow, if_neg (by omega)]
  have e3 : coeff n (X ^ 3 : PowerSeries ℤ) = 0 := by rw [coeff_X_pow, if_neg (by omega)]
  rw [hfin, map_add, map_add, map_add, coeff_C_mul, e2, e3]
  exact ⟨coeff n (B' ^ 2 * Q), by ring⟩

end V34A389474

open V34A389474 in
theorem OMA.solution : type_of% @OMA.S_oeis_a389474.main := by
  intro A h0 h1 h n hn
  exact main' A h0 h1 h n hn
