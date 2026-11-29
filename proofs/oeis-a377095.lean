import OMAStatements.S_oeis_a377095

namespace OMA.P_oeis_a377095

open PowerSeries
open scoped PowerSeries

private lemma residue {A H : ℚ⟦X⟧} (hA0 : constantCoeff A = 1) (hHA : H * A = X)
    (P : ℚ⟦X⟧) {m : ℕ} (hm : 1 ≤ m) :
    coeff (m - 1) (P.subst H * (d⁄dX ℚ H * A ^ m)) = coeff (m - 1) P := by
  have hH0 : constantCoeff H = 0 := by
    have := congrArg constantCoeff hHA
    simp only [map_mul, hA0, mul_one, constantCoeff_X] at this
    exact this
  have hHs : HasSubst H := HasSubst.of_constantCoeff_zero' hH0
  have hHA' : d⁄dX ℚ H * A + H * d⁄dX ℚ A = 1 := by
    have h := congrArg (d⁄dX ℚ) hHA
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X] at h
    linear_combination h
  have hHAsq : d⁄dX ℚ H * A ^ 2 = A - X * d⁄dX ℚ A := by
    calc d⁄dX ℚ H * A ^ 2 = (d⁄dX ℚ H * A) * A := by ring
      _ = (1 - H * d⁄dX ℚ A) * A := by linear_combination A * hHA'
      _ = A - (H * A) * d⁄dX ℚ A := by ring
      _ = A - X * d⁄dX ℚ A := by rw [hHA]
  let T : ℚ⟦X⟧ := ∑ j ∈ Finset.range m, C (coeff j P) * X ^ j
  have hPT : X ^ m ∣ P - T := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub, map_sum, Finset.sum_eq_single i]
    · simp [sub_self]
    · intro j _ hji
      simp [hji.symm]
    · intro hi'
      exact absurd (Finset.mem_range.mpr hi) hi'
  have hPT_subst : X ^ m ∣ (P - T).subst H := by
    obtain ⟨Q, hQ⟩ := hPT
    have hX_H : X ∣ H := X_dvd_iff.mpr hH0
    obtain ⟨U, hU⟩ := hX_H
    have h1 : (P - T).subst H = H ^ m * Q.subst H := by
      rw [hQ, ← coe_substAlgHom hHs, map_mul, map_pow]
      simp only [coe_substAlgHom, subst_X hHs]
    rw [h1, hU, mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _
  have hcoeff_rem : coeff (m - 1) ((P - T).subst H * (d⁄dX ℚ H * A ^ m)) = 0 := by
    obtain ⟨R, hR⟩ := hPT_subst
    rw [hR, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
  have hT_subst : T.subst H = ∑ j ∈ Finset.range m, C (coeff j P) * H ^ j := by
    dsimp only [T]
    rw [← coe_substAlgHom hHs, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, coe_substAlgHom, subst_C, subst_X hHs]
    rfl
  have hRHS : coeff (m - 1) (P.subst H * (d⁄dX ℚ H * A ^ m)) =
      ∑ j ∈ Finset.range m, coeff j P * coeff (m - 1) (H ^ j * d⁄dX ℚ H * A ^ m) := by
    have hsub : P.subst H = (P - T).subst H + T.subst H := by
      rw [← coe_substAlgHom hHs, ← map_add, coe_substAlgHom, sub_add_cancel]
    have hsplit : P.subst H * (d⁄dX ℚ H * A ^ m) =
        (P - T).subst H * (d⁄dX ℚ H * A ^ m) + T.subst H * (d⁄dX ℚ H * A ^ m) := by
      rw [hsub, add_mul]
    rw [hsplit, map_add, hcoeff_rem, zero_add, hT_subst, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, coeff_C_mul, mul_assoc]
  have hterm : ∀ j ∈ Finset.range m,
      coeff (m - 1) (H ^ j * d⁄dX ℚ H * A ^ m) = if j = m - 1 then 1 else 0 := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    split_ifs with hjeq
    · subst hjeq
      have hHA_m1 : H ^ (m - 1) * d⁄dX ℚ H * A ^ m =
          X ^ (m - 1) * (1 - H * d⁄dX ℚ A) := by
        calc H ^ (m - 1) * d⁄dX ℚ H * A ^ m
            = (H * A) ^ (m - 1) * (d⁄dX ℚ H * A) := by
              conv_lhs => rhs; rw [show m = (m - 1) + 1 by omega, pow_succ A (m - 1)]
              rw [mul_pow]; ring
          _ = X ^ (m - 1) * (1 - H * d⁄dX ℚ A) := by
              rw [hHA]; linear_combination X ^ (m - 1) * hHA'
      rw [hHA_m1, coeff_X_pow_mul', if_pos (le_refl _), Nat.sub_self,
        coeff_zero_eq_constantCoeff, map_sub, map_one, map_mul, hH0, zero_mul, sub_zero]
    · let s := m - 1 - j
      have hs : 1 ≤ s := by omega
      have hms : m = j + (s - 1) + 2 := by omega
      have hprod : H ^ j * d⁄dX ℚ H * A ^ m =
          X ^ j * (A ^ s - C (1 / (s : ℚ)) * X * d⁄dX ℚ (A ^ s)) := by
        have hdAs : d⁄dX ℚ (A ^ s) = C (s : ℚ) * A ^ (s - 1) * d⁄dX ℚ A := by
          rw [derivative_pow, ← map_natCast C s]
        have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsc : C (1 / (s : ℚ)) * C (s : ℚ) = 1 := by
          rw [← map_mul, one_div_mul_cancel hs0, map_one]
        calc H ^ j * d⁄dX ℚ H * A ^ m
            = (H * A) ^ j * (d⁄dX ℚ H * A ^ 2) * A ^ (s - 1) := by
              conv_lhs =>
                rw [hms, show j + (s - 1) + 2 = j + (2 + (s - 1)) by omega, pow_add A j,
                  pow_add A 2 (s - 1)]
              rw [mul_pow]; ring
          _ = X ^ j * (A ^ (s - 1) * A - X * A ^ (s - 1) * d⁄dX ℚ A) := by
              rw [hHA, hHAsq]; ring
          _ = X ^ j * (A ^ s - C (1 / (s : ℚ)) * X * d⁄dX ℚ (A ^ s)) := by
              rw [hdAs, show A ^ (s - 1) * A = A ^ s by rw [← pow_succ, Nat.sub_add_cancel hs]]
              rw [show C (1 / (s : ℚ)) * X * (C (s : ℚ) * A ^ (s - 1) * d⁄dX ℚ A) =
                  (C (1 / (s : ℚ)) * C (s : ℚ)) * X * A ^ (s - 1) * d⁄dX ℚ A by ring, hsc]
              ring
      rw [hprod, coeff_X_pow_mul', if_pos (by omega), show m - 1 - j = s by omega]
      rw [map_sub, mul_assoc, coeff_C_mul, show s = (s - 1) + 1 by omega, coeff_succ_X_mul,
        coeff_derivative, Nat.sub_add_cancel hs]
      have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hs, Nat.cast_one]
      field_simp
      ring
  have hsum : ∑ j ∈ Finset.range m, coeff j P * coeff (m - 1) (H ^ j * d⁄dX ℚ H * A ^ m) =
      coeff (m - 1) P := by
    rw [Finset.sum_congr rfl fun j hj => by rw [hterm j hj]]
    simp [Finset.mem_range.mpr (by omega : m - 1 < m)]
  rw [hRHS, hsum]

private lemma sqrt_exists (A : ℚ⟦X⟧) (hA0 : constantCoeff A = 1) :
    ∃ B : ℚ⟦X⟧, B ^ 2 = A ∧ constantCoeff B = 1 := by
  have hs : HasSubst (A - 1) := HasSubst.of_constantCoeff_zero' (by simp [hA0])
  have h1 : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) ^ 2 = 1 + X := by
    rw [sq, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num,
      binomialSeries_nat, pow_one]
  have hB0 : ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (A - 1)) ^ 2 = A := by
    rw [← coe_substAlgHom hs, ← map_pow, h1, map_add, map_one, coe_substAlgHom, subst_X hs]
    ring
  set B0 := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (A - 1)
  have hb : constantCoeff B0 ^ 2 = 1 := by rw [← map_pow, hB0, hA0]
  refine ⟨C (constantCoeff B0) * B0, ?_, ?_⟩
  · rw [mul_pow, ← map_pow, hb, map_one, one_mul, hB0]
  · rw [map_mul, constantCoeff_C, ← sq, hb]

private lemma coeff_X_deriv (F : ℚ⟦X⟧) (m : ℕ) :
    coeff m (X * d⁄dX ℚ F) = (m : ℚ) * coeff m F := by
  cases m with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

private lemma deriv_pow_C (B : ℚ⟦X⟧) (e : ℕ) :
    d⁄dX ℚ (B ^ (e + 1)) = C ((e : ℚ) + 1) * (B ^ e * d⁄dX ℚ B) := by
  rw [derivative_pow, Nat.add_sub_cancel, ← map_natCast C (e + 1)]
  push_cast
  ring

private lemma coeff_X_mul_pow (B : ℚ⟦X⟧) (e m : ℕ) :
    ((e : ℚ) + 1) * coeff m (X * (B ^ e * d⁄dX ℚ B)) = (m : ℚ) * coeff m (B ^ (e + 1)) := by
  rw [← coeff_X_deriv, deriv_pow_C,
    show X * (C ((e : ℚ) + 1) * (B ^ e * d⁄dX ℚ B)) =
      C ((e : ℚ) + 1) * (X * (B ^ e * d⁄dX ℚ B)) by ring, coeff_C_mul]

theorem key (A : ℚ⟦X⟧) (hA0 : constantCoeff A = 1) (hA1 : coeff 1 A = 1)
    (h1 : ∀ n : ℕ, 1 ≤ n → coeff (2 * n) (A ^ (3 * n)) = 3)
    (h2 : ∀ n : ℕ, 1 ≤ n →
      coeff (2 * n + 1) (A ^ (3 * n + 1)) = coeff (2 * n + 1) (A ^ (3 * n + 2)))
    (n : ℕ) (hn : 1 ≤ n) :
    coeff (2 * n + 1) (A ^ (3 * n + 1)) =
      (-1) ^ n * (3 * (n : ℚ) + 2) * ∏ k ∈ Finset.Icc 1 n, (3 * (k : ℚ) + 1) := by
  obtain ⟨B, hBA, hB0⟩ := sqrt_exists A hA0
  have hpowA : ∀ k, A ^ k = B ^ (2 * k) := fun k => by rw [← hBA, ← pow_mul]
  set φ := B ^ 3 with hφ
  have hφ0 : constantCoeff φ = 1 := by simp [hφ, hB0]
  set Bi := B⁻¹ with hBi
  have hBBi : B * Bi = 1 := PowerSeries.mul_inv_cancel B (by rw [hB0]; exact one_ne_zero)
  set H := X * φ⁻¹ with hH
  have hHφ : H * φ = X := by
    rw [hH, mul_assoc, PowerSeries.inv_mul_cancel φ (by rw [hφ0]; exact one_ne_zero), mul_one]
  have hH0 : constantCoeff H = 0 := by simp [hH]
  have hH1 : coeff 1 H = 1 := by
    have hφi : constantCoeff φ⁻¹ = 1 := by
      have := congrArg constantCoeff
        (PowerSeries.inv_mul_cancel φ (by rw [hφ0]; exact one_ne_zero))
      rw [map_mul, hφ0, mul_one, map_one] at this
      exact this
    rw [hH, coeff_succ_X_mul, coeff_zero_eq_constantCoeff, hφi]
  have hHs : HasSubst H := HasSubst.of_constantCoeff_zero' hH0
  have hunit : IsUnit (coeff 1 H) := by rw [hH1]; exact isUnit_one
  set G := H.substInvOfIsUnit hunit with hG
  have hGs : HasSubst G := HasSubst.substInvOfIsUnit H hunit
  have hGH : G.subst H = X := subst_substInvOfIsUnit_left H hH0 hunit
  have pull : ∀ F : ℚ⟦X⟧, PowerSeries.subst H (PowerSeries.subst G F : ℚ⟦X⟧) = F := fun F => by
    rw [subst_comp_subst_apply hGs hHs, hGH, X_subst]
  have transfer : ∀ (F : ℚ⟦X⟧) (m : ℕ),
      coeff m (PowerSeries.subst G F : ℚ⟦X⟧) = coeff m (F * (d⁄dX ℚ H * φ ^ (m + 1))) := by
    intro F m
    have := residue hφ0 hHφ (PowerSeries.subst G F : ℚ⟦X⟧) (m := m + 1) (by omega)
    rw [Nat.add_sub_cancel, pull] at this
    exact this.symm
  have hdH : d⁄dX ℚ H * φ = 1 - H * d⁄dX ℚ φ := by
    have h := congrArg (d⁄dX ℚ) hHφ
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X] at h
    linear_combination h
  have hdφ : d⁄dX ℚ φ = 3 * B ^ 2 * d⁄dX ℚ B := by
    rw [hφ, derivative_pow]
    push_cast
    ring
  set U : ℚ⟦X⟧ := B.subst G with hU
  set V : ℚ⟦X⟧ := Bi.subst G with hV
  -- (a)
  have ha : ∀ m : ℕ, (3 * (m : ℚ) + 1) * coeff m U = coeff m (B ^ (3 * m + 1)) := by
    intro m
    have e : B * (d⁄dX ℚ H * φ ^ (m + 1)) =
        B ^ (3 * m + 1) - 3 * (X * (B ^ (3 * m) * d⁄dX ℚ B)) := by
      calc B * (d⁄dX ℚ H * φ ^ (m + 1)) = B * φ ^ m * (d⁄dX ℚ H * φ) := by ring
        _ = B * φ ^ m * (1 - H * (3 * B ^ 2 * d⁄dX ℚ B)) := by rw [hdH, hdφ]
        _ = B ^ (3 * m + 1) - 3 * ((H * φ) * (B ^ (3 * m) * d⁄dX ℚ B)) := by
          rw [hφ]; ring
        _ = _ := by rw [hHφ]
    have hq := coeff_X_mul_pow B (3 * m) m
    rw [hU, transfer, e, map_sub]
    push_cast at hq ⊢
    rw [show (3 : ℚ⟦X⟧) * (X * (B ^ (3 * m) * d⁄dX ℚ B)) =
      C (3 : ℚ) * (X * (B ^ (3 * m) * d⁄dX ℚ B)) by rw [map_ofNat], coeff_C_mul]
    linear_combination (-3 : ℚ) * hq
  -- (b)
  have hb : ∀ k : ℕ, (3 * (k : ℚ) + 2) * coeff (k + 1) V = -coeff (k + 1) (B ^ (3 * k + 2)) := by
    intro k
    have e : Bi * (d⁄dX ℚ H * φ ^ (k + 1 + 1)) =
        B ^ (3 * k + 2) - 3 * (X * (B ^ (3 * k + 1) * d⁄dX ℚ B)) := by
      calc Bi * (d⁄dX ℚ H * φ ^ (k + 1 + 1))
          = (B * Bi) * B ^ (3 * k + 2) * (d⁄dX ℚ H * φ) := by rw [hφ]; ring
        _ = B ^ (3 * k + 2) * (1 - H * (3 * B ^ 2 * d⁄dX ℚ B)) := by
          rw [hBBi, hdH, hdφ]; ring
        _ = B ^ (3 * k + 2) - 3 * ((H * φ) * (B ^ (3 * k + 1) * d⁄dX ℚ B)) := by
          rw [hφ]; ring
        _ = _ := by rw [hHφ]
    have hq := coeff_X_mul_pow B (3 * k + 1) (k + 1)
    rw [hV, transfer, e, map_sub]
    rw [show (3 : ℚ⟦X⟧) * (X * (B ^ (3 * k + 1) * d⁄dX ℚ B)) =
      C (3 : ℚ) * (X * (B ^ (3 * k + 1) * d⁄dX ℚ B)) by rw [map_ofNat], coeff_C_mul]
    push_cast at hq ⊢
    linear_combination (-3 : ℚ) * hq
  -- (c)
  set L := X * d⁄dX ℚ U * V with hL
  have hL0 : coeff 0 L = 0 := by
    rw [hL, coeff_zero_eq_constantCoeff, map_mul, map_mul, constantCoeff_X, zero_mul, zero_mul]
  have hUH : U.subst H = B := pull B
  have hchain : d⁄dX ℚ B = (d⁄dX ℚ U).subst H * d⁄dX ℚ H := by
    rw [← derivative_subst hHs, hUH]
  have hl : ∀ k : ℕ, 3 * coeff (k + 1) L = coeff (k + 1) (B ^ (3 * (k + 1))) := by
    intro k
    have hres := residue hφ0 hHφ L (m := k + 1 + 1) (by omega)
    rw [Nat.add_sub_cancel] at hres
    have hLH : L.subst H = H * (d⁄dX ℚ U).subst H * Bi := by
      rw [hL, ← coe_substAlgHom hHs, map_mul, map_mul, coe_substAlgHom, subst_X hHs, hV, pull]
    have e : L.subst H * (d⁄dX ℚ H * φ ^ (k + 1 + 1)) =
        X * (B ^ (3 * k + 2) * d⁄dX ℚ B) := by
      rw [hLH, hchain]
      calc H * (d⁄dX ℚ U).subst H * Bi * (d⁄dX ℚ H * φ ^ (k + 1 + 1))
          = (H * φ) * ((B * Bi) * B ^ (3 * k + 2)) * ((d⁄dX ℚ U).subst H * d⁄dX ℚ H) := by
            rw [hφ]; ring
        _ = _ := by rw [hHφ, hBBi]; ring
    rw [e] at hres
    have hq := coeff_X_mul_pow B (3 * k + 2) (k + 1)
    rw [show 3 * k + 2 + 1 = 3 * (k + 1) by ring] at hq
    rw [← hres]
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hk
    push_cast at hq ⊢
    linear_combination hq
  -- U V = 1
  have hUV : U * V = 1 := by
    rw [hU, hV, ← coe_substAlgHom hGs, ← map_mul, hBBi, map_one]
  have hdU : X * d⁄dX ℚ U = L * U := by
    rw [hL]
    linear_combination (-(X * d⁄dX ℚ U)) * hUV
  have hu0 : coeff 0 U = 1 := by
    have := ha 0
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, pow_one] at this
    rw [this, coeff_zero_eq_constantCoeff, hB0]
  have hu1 : coeff 1 U = 1 / 2 := by
    have hc : coeff 1 (A * A) = 2 := by
      rw [coeff_mul, Finset.Nat.antidiagonal_succ]
      simp [coeff_zero_eq_constantCoeff_apply, hA0, hA1]
      norm_num
    have := ha 1
    rw [show 3 * 1 + 1 = 2 * 2 by norm_num, ← hpowA, sq, hc] at this
    push_cast at this
    linarith
  -- reflection
  set r := rescale (-1 : ℚ) with hr
  set Um := r U with hUm
  set Lm := r L with hLm
  have sk : ∀ k : ℕ, coeff k (L + Lm) = if (k % 2 = 0 ∧ 2 ≤ k) then 2 else 0 := by
    intro k
    rw [map_add, hLm, hr, coeff_rescale]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rcases j with _ | i
      · simp [hL0]
      · have h3 := hl (2 * i + 1)
        rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring,
          show 3 * (2 * (i + 1)) = 2 * (3 * (i + 1)) by ring, ← hpowA, h1 (i + 1) (by omega)] at h3
        rw [if_pos (by omega), pow_mul]
        norm_num
        linarith
    · rw [if_neg (by omega), pow_succ, pow_mul]
      norm_num
  have hS : (L + Lm) * (1 - X ^ 2) = 2 * X ^ 2 := by
    ext k
    rw [mul_sub, mul_one, map_sub, mul_comm (L + Lm) (X ^ 2), coeff_X_pow_mul',
      show (2 : ℚ⟦X⟧) * X ^ 2 = C (2 : ℚ) * X ^ 2 by rw [map_ofNat], coeff_C_mul, coeff_X_pow]
    rcases k with _ | _ | _ | k
    · simp [sk]
    · simp [sk]
    · simp [sk]
    · simp only [sk]
      split_ifs <;> first | (exfalso; omega) | norm_num
  have hUm' : X * d⁄dX ℚ Um = Lm * Um := by
    ext n
    rw [coeff_X_deriv, hLm, hUm, ← map_mul, ← hdU, hr, coeff_rescale, coeff_rescale,
      coeff_X_deriv]
    ring
  have hd1 : d⁄dX ℚ (1 - X ^ 2 : ℚ⟦X⟧) = -(2 * X) := by
    rw [map_sub, Derivation.map_one_eq_zero, derivative_pow, derivative_X]
    push_cast
    ring
  set P := U * Um * (1 - X ^ 2) with hP
  have hP' : X * d⁄dX ℚ P = 0 := by
    rw [hP, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hd1]
    linear_combination (Um * (1 - X ^ 2)) * hdU + (U * (1 - X ^ 2)) * hUm' + (U * Um) * hS
  have hP1 : P = 1 := by
    ext n
    rcases n with _ | k
    · rw [coeff_zero_eq_constantCoeff, hP, map_mul, map_mul, ← coeff_zero_eq_constantCoeff,
        hUm, hr, coeff_rescale, hu0]
      simp
    · have := coeff_X_deriv P (k + 1)
      rw [hP', map_zero] at this
      rw [coeff_one, if_neg (by omega)]
      have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp this.symm).resolve_left hk
  have hVm : V = Um * (1 - X ^ 2) := by
    calc V = V * P := by rw [hP1, mul_one]
      _ = (U * V) * Um * (1 - X ^ 2) := by rw [hP]; ring
      _ = _ := by rw [hUV, one_mul]
  have hvm : ∀ i : ℕ, coeff (2 * i + 3) V = coeff (2 * i + 1) U - coeff (2 * i + 3) U := by
    intro i
    rw [hVm, mul_sub, mul_one, map_sub, mul_comm Um (X ^ 2), coeff_X_pow_mul', if_pos (by omega),
      show 2 * i + 3 - 2 = 2 * i + 1 by omega, hUm, hr, coeff_rescale, coeff_rescale,
      show (-1 : ℚ) ^ (2 * i + 3) = -1 by rw [pow_succ, pow_succ, pow_succ, pow_mul]; norm_num,
      show (-1 : ℚ) ^ (2 * i + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
    ring
  -- recurrence
  have hrec : ∀ i : ℕ, coeff (2 * i + 3) U = -(3 * (i : ℚ) + 4) * coeff (2 * i + 1) U := by
    intro i
    have e2 := h2 (i + 1) (by omega)
    rw [hpowA, hpowA, show 2 * (i + 1) + 1 = 2 * i + 2 + 1 by ring,
      show 2 * (3 * (i + 1) + 1) = 3 * (2 * i + 2) + 2 by ring,
      show 2 * (3 * (i + 1) + 2) = 3 * (2 * i + 3) + 1 by ring] at e2
    have eb := hb (2 * i + 2)
    have ea := ha (2 * i + 3)
    rw [show 2 * i + 2 + 1 = 2 * i + 3 by ring] at e2 eb
    rw [hvm] at eb
    push_cast at eb ea
    linear_combination (1 / 2 : ℚ) * (eb + ea - e2)
  have hu : ∀ n : ℕ, coeff (2 * n + 1) U =
      (1 / 2) * (-1) ^ n * ∏ k ∈ Finset.Icc 1 n, (3 * (k : ℚ) + 1) := by
    intro n
    induction n with
    | zero => simp [hu1]
    | succ j ih =>
      rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring, hrec, ih,
        Finset.prod_Icc_succ_top (by omega : 1 ≤ j + 1)]
      push_cast
      ring
  -- final
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  have eb := hb (2 * i + 2)
  rw [show 2 * i + 2 + 1 = 2 * i + 3 by ring, hvm, hrec, hu] at eb
  rw [hpowA, show 2 * (i + 1) + 1 = 2 * i + 3 by ring,
    show 2 * (3 * (i + 1) + 1) = 3 * (2 * i + 2) + 2 by ring,
    Finset.prod_Icc_succ_top (by omega : 1 ≤ i + 1)]
  push_cast at eb ⊢
  linear_combination eb

end OMA.P_oeis_a377095

theorem OMA.solution : type_of% @OMA.S_oeis_a377095.main := by
  intro A hA0 hA1 h1 h2 n hn
  exact OMA.P_oeis_a377095.key A hA0 hA1 h1 h2 n hn
