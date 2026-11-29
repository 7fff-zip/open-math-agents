import OMAStatements.S_oeis_a232692

open PowerSeries OMA.S_oeis_a232692

namespace OMA.P_oeis_a232692

lemma integral_const (F : PowerSeries ℚ) : constantCoeff (integral F) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [integral]

lemma derivative_integral (F : PowerSeries ℚ) : d⁄dX ℚ (integral F) = F := by
  ext n
  rw [coeff_derivative]
  simp only [integral, coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  push_cast
  field_simp

lemma exp_subst_const {a : PowerSeries ℚ} (ha : constantCoeff a = 0) :
    constantCoeff ((exp ℚ).subst a) = 1 := by
  have hs : HasSubst a := HasSubst.of_constantCoeff_zero ha
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hs, finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [coeff_zero_eq_constantCoeff, ha, zero_pow hd]

lemma deriv_exp_subst {a : PowerSeries ℚ} (ha : constantCoeff a = 0) :
    d⁄dX ℚ ((exp ℚ).subst a) = (exp ℚ).subst a * d⁄dX ℚ a := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero ha), derivative_exp]

noncomputable def E : PowerSeries ℚ := rescale (-5 : ℚ) (exp ℚ)

noncomputable def P : PowerSeries ℚ := C (1 / 25 : ℚ) * (8 * (1 - E) - 15 * (X * E))

lemma C8 : (8 : ℚ⟦X⟧) = C 8 := (map_ofNat C 8).symm

lemma C15 : (15 : ℚ⟦X⟧) = C 15 := (map_ofNat C 15).symm

lemma P_const : constantCoeff P = 0 := by
  rw [P, C8, C15, ← coeff_zero_eq_constantCoeff_apply]
  simp [E, coeff_C_mul, coeff_rescale, coeff_one, map_sub]

lemma P_coeff1 : coeff 1 P = 1 := by
  rw [P, C8, C15]
  simp [E, coeff_C_mul, coeff_rescale, coeff_succ_X_mul, coeff_one, map_sub]
  norm_num

lemma P_unit : IsUnit (coeff 1 P) := by
  rw [P_coeff1]
  exact isUnit_one

noncomputable def L : PowerSeries ℚ := substInvOfIsUnit P P_unit

lemma hL : HasSubst L := HasSubst.substInvOfIsUnit P P_unit

lemma L_const : constantCoeff L = 0 := constantCoeff_substInvOfIsUnit P P_unit

noncomputable def G : PowerSeries ℚ := (exp ℚ).subst L

noncomputable def K : PowerSeries ℚ := (exp ℚ).subst ((-5 : ℚ) • L)

lemma G_const : constantCoeff G = 1 := exp_subst_const L_const

lemma K_const : constantCoeff K = 1 := exp_subst_const (by simp [L_const])

lemma dG : d⁄dX ℚ G = G * d⁄dX ℚ L := deriv_exp_subst L_const

lemma dK : d⁄dX ℚ K = K * ((-5 : ℚ) • d⁄dX ℚ L) := by
  rw [K, deriv_exp_subst (by simp [L_const]), Derivation.map_smul]

lemma KG : K * G ^ 5 = 1 := by
  apply derivative.ext
  · rw [Derivation.leibniz, derivative_pow, dK, dG, Derivation.map_one_eq_zero]
    simp only [smul_eq_mul, smul_eq_C_mul, map_neg, map_ofNat, Nat.cast_ofNat]
    ring
  · simp [K_const, G_const]

lemma EL : E.subst L = K := by
  rw [E, rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X' _) hL, subst_smul hL,
    subst_X hL]
  rfl

lemma rel : 8 * (1 - K) - 15 * (L * K) = 25 * X := by
  have h : P.subst L = X := subst_substInvOfIsUnit_right P P_const P_unit
  rw [P, ← coe_substAlgHom hL] at h
  simp only [map_mul, map_sub, map_one, map_ofNat] at h
  rw [coe_substAlgHom hL, EL, subst_X hL, subst_C] at h
  change C (1 / 25 : ℚ) * (8 * (1 - K) - 15 * (L * K)) = X at h
  have h25 : (25 : ℚ⟦X⟧) * C (1 / 25 : ℚ) = 1 := by
    rw [show (25 : ℚ⟦X⟧) = C 25 from (map_ofNat C 25).symm, ← map_mul]
    norm_num
  calc _ = (25 * C (1 / 25 : ℚ)) * (8 * (1 - K) - 15 * (L * K)) := by rw [h25, one_mul]
    _ = 25 * X := by rw [mul_assoc, h]

lemma T : 8 * (G ^ 5 - 1) - 15 * L = 25 * X * G ^ 5 := by
  linear_combination G ^ 5 * rel + (8 + 15 * L) * KG

lemma D8 : d⁄dX ℚ (8 : ℚ⟦X⟧) = 0 := by rw [C8]; exact derivative_C

lemma D15 : d⁄dX ℚ (15 : ℚ⟦X⟧) = 0 := by rw [C15]; exact derivative_C

lemma D25 : d⁄dX ℚ (25 : ℚ⟦X⟧) = 0 := by rw [← map_ofNat C 25]; exact derivative_C

lemma ne25 : (25 : ℚ⟦X⟧) ≠ 0 := by
  intro h0
  have := congrArg constantCoeff h0
  rw [show (25 : ℚ⟦X⟧) = C 25 from (map_ofNat C 25).symm, constantCoeff_C, map_zero] at this
  norm_num at this

lemma Lp : d⁄dX ℚ L * (1 + 3 * L) = G ^ 5 := by
  have DT := congrArg (d⁄dX ℚ) T
  simp only [Derivation.leibniz, derivative_pow, derivative_X, map_sub, smul_eq_mul,
    Derivation.map_one_eq_zero, dG, D8, D15, D25] at DT
  norm_num at DT
  have h : (25 : ℚ⟦X⟧) * (d⁄dX ℚ L * (1 + 3 * L) - G ^ 5) = 0 := by
    linear_combination DT - 5 * d⁄dX ℚ L * T
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h ne25
  · exact sub_eq_zero.mp h

lemma G3L : G ^ 3 * L = integral (G ^ 8) := by
  apply derivative.ext
  · rw [derivative_integral, Derivation.leibniz, derivative_pow, dG]
    simp only [smul_eq_mul]
    norm_num
    linear_combination G ^ 3 * Lp
  · simp [L_const, integral_const]

lemma Geq : G = (exp ℚ).subst ((G ^ 3)⁻¹ * integral (G ^ 8)) := by
  have h : (G ^ 3)⁻¹ * integral (G ^ 8) = L := by
    rw [← G3L, ← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [G_const]), one_mul]
  rw [h]
  rfl

noncomputable def w : PowerSeries ℚ := (1 + 3 * L)⁻¹

lemma c13 : constantCoeff (1 + 3 * L) = 1 := by simp [L_const]

lemma hw1 : (1 + 3 * L) * w = 1 := PowerSeries.mul_inv_cancel _ (by rw [c13]; norm_num)

lemma w_const : constantCoeff w = 1 := by
  rw [w, constantCoeff_inv, c13, inv_one]

lemma dL : d⁄dX ℚ L = G ^ 5 * w := by
  linear_combination w * Lp - d⁄dX ℚ L * hw1

lemma dG2 : d⁄dX ℚ G = G ^ 6 * w := by
  rw [dG, dL]
  ring

lemma D3 : d⁄dX ℚ (3 : ℚ⟦X⟧) = 0 := by rw [← map_ofNat C 3]; exact derivative_C

lemma dw : d⁄dX ℚ w = -3 * G ^ 5 * w ^ 3 := by
  rw [w, derivative_inv', map_add, Derivation.map_one_eq_zero, Derivation.leibniz, D3, dL]
  simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
  rw [← w]
  ring

/-- One step of the recursion for b(m,j) = (-1)^j c(m,j):
b(m+1,j) = (5m+1) b(m,j) + 3 (m+j-1) b(m,j-1); here k = m + j. -/
def stepN (m5 : ℕ) : ℕ → List ℕ → ℕ → List ℕ
  | k, [], prev => [3 * (k - 1) * prev]
  | k, a :: r, prev => (m5 * a + 3 * (k - 1) * prev) :: stepN m5 (k + 1) r a

def rowsN : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => stepN (5 * m + 1) m (rowsN m) 0

lemma stepN_length (m5 : ℕ) : ∀ (r : List ℕ) (k prev : ℕ),
    (stepN m5 k r prev).length = r.length + 1
  | [], _, _ => rfl
  | _ :: r, k, _ => by simp [stepN, stepN_length m5 r (k + 1)]

lemma rowsN_length : ∀ m, (rowsN m).length = m + 1
  | 0 => rfl
  | m + 1 => by simp [rowsN, stepN_length, rowsN_length m]

lemma stepN_getD (m5 : ℕ) : ∀ (r : List ℕ) (k i prev : ℕ),
    (stepN m5 k r prev).getD i 0 = m5 * r.getD i 0 +
      3 * (k + i - 1) * (if i = 0 then prev else r.getD (i - 1) 0)
  | [], k, i, prev => by
    rcases i with _ | i
    · simp [stepN]
    · simp [stepN]
  | a :: r, k, i, prev => by
    rcases i with _ | i
    · simp [stepN]
    · rw [stepN, List.getD_cons_succ, stepN_getD m5 r (k + 1) i a]
      rcases i with _ | i
      · simp
      · simp only [List.getD_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
          Nat.add_sub_cancel]
        ring_nf

def cf (m j : ℕ) : ℤ := (-1) ^ j * ((rowsN m).getD j 0 : ℤ)

lemma cf_succ (m j : ℕ) : cf (m + 1) j = (5 * (m : ℤ) + 1) * cf m j -
    3 * ((m : ℤ) + (j : ℤ) - 1) * (if j = 0 then 0 else cf m (j - 1)) := by
  rw [cf, rowsN, stepN_getD]
  rcases j with _ | j
  · simp [cf]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel, cf]
    rw [show m + (j + 1) - 1 = m + j by omega]
    push_cast
    ring

lemma cf_out (m : ℕ) : cf m (m + 1) = 0 := by
  rw [cf, List.getD_eq_default]
  · simp
  · rw [rowsN_length]

noncomputable def S (y : ℚ⟦X⟧) (m : ℕ) : ℚ⟦X⟧ :=
  ∑ j ∈ Finset.range (m + 1), (cf m j : ℚ⟦X⟧) * y ^ (m + j)

noncomputable def S' (y : ℚ⟦X⟧) (m : ℕ) : ℚ⟦X⟧ :=
  ∑ j ∈ Finset.range (m + 1), (cf m j : ℚ⟦X⟧) * ((m + j : ℕ) : ℚ⟦X⟧) * y ^ (m + j - 1)

lemma pow_aux (y : ℚ⟦X⟧) (n : ℕ) : (n : ℚ⟦X⟧) * y ^ (n - 1) * y ^ 3 = n * y ^ (n + 2) := by
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel]
    ring

lemma S_succ (y : ℚ⟦X⟧) (m : ℕ) :
    S y (m + 1) = (5 * (m : ℚ⟦X⟧) + 1) * y * S y m - 3 * y ^ 3 * S' y m := by
  have hA : ∑ j ∈ Finset.range (m + 2), ((5 * (m : ℤ) + 1) * cf m j : ℤ) * y ^ (m + 1 + j) =
      (5 * (m : ℚ⟦X⟧) + 1) * y * S y m := by
    rw [Finset.sum_range_succ, cf_out, S, Finset.mul_sum]
    simp only [mul_zero, Int.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have hB : ∑ j ∈ Finset.range (m + 2),
      ((3 * ((m : ℤ) + (j : ℤ) - 1) * (if j = 0 then 0 else cf m (j - 1)) : ℤ) : ℚ⟦X⟧) *
        y ^ (m + 1 + j) = 3 * y ^ 3 * S' y m := by
    rw [Finset.sum_range_succ', S', Finset.mul_sum]
    simp only [if_true, mul_zero, Int.cast_zero, zero_mul, add_zero, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := pow_aux y (m + j)
    push_cast at this ⊢
    linear_combination (-3 * (cf m j : ℚ⟦X⟧)) * this
  rw [← hA, ← hB, ← Finset.sum_sub_distrib, S]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cf_succ]
  push_cast
  ring

lemma DS (m : ℕ) : d⁄dX ℚ (S w m) = S' w m * d⁄dX ℚ w := by
  rw [S, map_sum, S', Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, derivative_pow, Derivation.map_intCast]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

lemma iter (m : ℕ) : (d⁄dX ℚ)^[m] G = G ^ (5 * m + 1) * S w m := by
  induction m with
  | zero => simp [S, cf, rowsN]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, DS, derivative_pow, dG2, dw,
      S_succ]
    simp only [smul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring

/-- Sums of the entries in even and in odd positions. -/
def altS : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | a :: l => ((altS l).2 + a, (altS l).1)

lemma sum_alt (l : List ℕ) :
    ∑ j ∈ Finset.range l.length, ((-1 : ℚ) ^ j * (l.getD j 0 : ℚ)) =
      ((altS l).1 : ℚ) - ((altS l).2 : ℚ) := by
  induction l with
  | nil => simp [altS]
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_succ, altS]
    have : ∑ i ∈ Finset.range t.length, (-1 : ℚ) ^ i * -1 * (t.getD i 0 : ℚ) =
        -∑ i ∈ Finset.range t.length, (-1 : ℚ) ^ i * (t.getD i 0 : ℚ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this, ih]
    push_cast
    ring

lemma constS (m : ℕ) :
    constantCoeff (S w m) = ((altS (rowsN m)).1 : ℚ) - ((altS (rowsN m)).2 : ℚ) := by
  rw [S, map_sum, ← sum_alt, rowsN_length]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [w_const, cf]

lemma fact_coeff (m : ℕ) : (m.factorial : ℚ) * coeff m G =
    ((altS (rowsN m)).1 : ℚ) - ((altS (rowsN m)).2 : ℚ) := by
  rw [← constantCoeff_iterate_derivative, iter, map_mul, map_pow, G_const, one_pow, one_mul, constS]

lemma rows430 : (altS (rowsN 430)).1 < (altS (rowsN 430)).2 := by decide +kernel

lemma coeff430 : coeff 430 G < 0 := by
  have h := fact_coeff 430
  have hneg : ((altS (rowsN 430)).1 : ℚ) - ((altS (rowsN 430)).2 : ℚ) < 0 := by
    have : ((altS (rowsN 430)).1 : ℚ) < ((altS (rowsN 430)).2 : ℚ) := by exact_mod_cast rows430
    linarith
  have hf : (0 : ℚ) < ((Nat.factorial 430 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  by_contra hc
  have := mul_nonneg hf.le (not_lt.mp hc)
  linarith

lemma A047399_four : A047399 4 = 8 := by
  have h := Nat.nth_count (p := fun m => m % 8 = 0 ∨ m % 8 = 3 ∨ m % 8 = 6) (n := 8) (by decide)
  have hc : Nat.count (fun m => m % 8 = 0 ∨ m % 8 = 3 ∨ m % 8 = 6) 8 = 3 := by decide
  rw [hc] at h
  exact h

theorem disproof_main : ¬ (type_of% @OMA.S_oeis_a232692.main) := by
  intro h
  have := h 3 (by norm_num) 8 (by rw [show 3 + 1 = 4 from rfl, A047399_four]) G ⟨G_const, Geq⟩ 430
  linarith [coeff430]

end OMA.P_oeis_a232692

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a232692.main) :=
  OMA.P_oeis_a232692.disproof_main
