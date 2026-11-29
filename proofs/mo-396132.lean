import OMAStatements.S_mo_396132
import Mathlib

namespace OMA.P396132

open Polynomial

variable {K : Type} [Field K]

theorem eval_reflect (x : K) (hx : x ≠ 0) (M : ℕ) (f : K[X]) (hf : f.natDegree ≤ M) :
    eval x⁻¹ (reflect M f) * x ^ M = eval x f := by
  let _ : Invertible x := invertibleOfNonzero hx
  have h := eval₂_reflect_mul_pow (RingHom.id K) x M f hf
  rwa [invOf_eq_inv, eval₂_id, eval₂_id] at h

theorem reflect_shift (N : ℕ) (f : K[X]) (hf : f.natDegree ≤ N) :
    reflect (N + 1) f = X * reflect N f := by
  have h := reflect_mul (1 : K[X]) f (F := 1) (G := N) (by simp) hf
  rw [one_mul, reflect_one, pow_one, add_comm 1 N] at h
  exact h

theorem reflect_one_X_sub_C (r : K) : reflect 1 (X - C r) = 1 - C r * X := by
  rw [reflect_sub, reflect_one_X, reflect_C, pow_one]

theorem key [IsAlgClosed K] (h2 : (2 : K) ≠ 0) : ∀ (N : ℕ) (Q : K[X]), Q.natDegree ≤ 2 * N →
    reflect (2 * N) Q = Q → ∃ p : K[X], p.natDegree ≤ N ∧ p * reflect N p = Q := by
  intro N
  induction N with
  | zero =>
    intro Q hQ _
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_eq_mul_self (Q.coeff 0)
    refine ⟨C b, by simp, ?_⟩
    rw [eq_C_of_natDegree_le_zero hQ, reflect_C, pow_zero, mul_one, ← C_mul, hb]
  | succ N ih =>
    intro Q hQd hQr
    by_cases h0 : Q.coeff 0 = 0
    · obtain ⟨Q1, rfl⟩ := X_dvd_iff.mpr h0
      have hd1 : Q1.natDegree ≤ 2 * N + 1 := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro k hk
        have := (natDegree_le_iff_coeff_eq_zero.mp hQd) (k + 1) (by omega)
        rwa [coeff_X_mul] at this
      have hr1 : reflect (2 * N + 1) Q1 = X * Q1 := by
        have h := reflect_mul (X : K[X]) Q1 (F := 1) (G := 2 * N + 1) (by simp) hd1
        rw [reflect_one_X, one_mul, show 1 + (2 * N + 1) = 2 * (N + 1) by ring, hQr] at h
        exact h.symm
      have hc : Q1.coeff (2 * N + 1) = 0 := by
        have h := congrArg (fun f => f.coeff 0) hr1
        simp only [coeff_reflect, revAt_zero, coeff_X_mul_zero] at h
        exact h
      have hd2 : Q1.natDegree ≤ 2 * N := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro k hk
        rcases Nat.lt_or_ge (2 * N + 1) k with h | h
        · exact (natDegree_le_iff_coeff_eq_zero.mp hd1) k (by exact_mod_cast h)
        · have : k = 2 * N + 1 := by omega
          rw [this, hc]
      have hr2 : reflect (2 * N) Q1 = Q1 := by
        rw [reflect_shift _ _ hd2] at hr1
        exact mul_left_cancel₀ X_ne_zero hr1
      obtain ⟨p, hpd, hp⟩ := ih Q1 hd2 hr2
      refine ⟨p, by omega, ?_⟩
      rw [reflect_shift _ _ hpd, ← hp]
      ring
    · -- the top coefficient equals the constant coefficient
      have hcM : Q.coeff (2 * (N + 1)) = Q.coeff 0 := by
        have h := congrArg (fun f => f.coeff 0) hQr
        simp only [coeff_reflect, revAt_zero] at h
        exact h
      have hQ0 : Q ≠ 0 := by
        rintro rfl
        exact h0 (coeff_zero _)
      have hnd : Q.natDegree = 2 * (N + 1) :=
        le_antisymm hQd (le_natDegree_of_ne_zero (by rw [hcM]; exact h0))
      have hdeg : Q.degree ≠ 0 := by
        rw [degree_eq_natDegree hQ0, hnd]
        exact_mod_cast (by omega : 2 * (N + 1) ≠ 0)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q hdeg
      have hr0 : r ≠ 0 := by
        rintro rfl
        apply h0
        rw [coeff_zero_eq_eval_zero]
        exact hr
      have hrinv : IsRoot Q r⁻¹ := by
        have h := eval_reflect r hr0 _ Q hQd
        rw [hQr, hr.eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hr0)
      -- the quadratic factor
      have hD : (X - C r) * (X - C r⁻¹) ∣ Q := by
        by_cases hrr : r = r⁻¹
        · have hrr1 : r * r = 1 :=
            calc r * r = r * r⁻¹ := congrArg (r * ·) hrr
              _ = 1 := mul_inv_cancel₀ hr0
          set R := Q /ₘ (X - C r) with hRdef
          have hQR : (X - C r) * R = Q := mul_divByMonic_eq_iff_isRoot.mpr hr
          have hRd : R.natDegree ≤ 2 * N + 1 := by
            rw [hRdef, natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]
            omega
          have hrefl : R = C (-r) * reflect (2 * N + 1) R := by
            have h := reflect_mul (X - C r) R (F := 1) (G := 2 * N + 1)
              (by rw [natDegree_X_sub_C]) hRd
            rw [hQR, show 1 + (2 * N + 1) = 2 * (N + 1) by ring, hQr,
              reflect_one_X_sub_C] at h
            have h1 : (1 : K[X]) - C r * X = C (-r) * (X - C r) := by
              have : C r * C r = (1 : K[X]) := by rw [← C_mul, hrr1, C_1]
              rw [C_neg]
              linear_combination (-1 : K[X]) * this
            rw [h1, ← hQR, mul_assoc, mul_left_comm] at h
            exact mul_left_cancel₀ (X_sub_C_ne_zero r) h
          have hRr : R.eval r = 0 := by
            have he := eval_reflect r hr0 _ R hRd
            rw [← hrr] at he
            have hpow : r ^ (2 * N + 1) = r := by
              rw [pow_succ, pow_mul, sq, hrr1, one_pow, one_mul]
            rw [hpow] at he
            have h3 := congrArg (eval r) hrefl
            rw [eval_mul, eval_C] at h3
            have h4 : 2 * R.eval r = 0 := by linear_combination h3 - he
            exact (mul_eq_zero.mp h4).resolve_left h2
          rw [← hrr, ← hQR]
          exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr hRr)
        · have hcop : IsCoprime (X - C r) (X - C r⁻¹) :=
            isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr hrr))
          exact hcop.mul_dvd (dvd_iff_isRoot.mpr hr) (dvd_iff_isRoot.mpr hrinv)
      set p0 : K[X] := X - C r with hp0
      set D0 : K[X] := p0 * reflect 1 p0 with hD0
      have hD0eq : D0 = C (-r) * ((X - C r) * (X - C r⁻¹)) := by
        rw [hD0, hp0, reflect_one_X_sub_C]
        have : C r * C r⁻¹ = (1 : K[X]) := by rw [← C_mul, mul_inv_cancel₀ hr0, C_1]
        rw [C_neg]
        linear_combination (-(X - C r)) * this
      have hunit : IsUnit (C (-r)) := isUnit_C.mpr (Ne.isUnit (neg_ne_zero.mpr hr0))
      have hD0dvd : D0 ∣ Q := by
        rw [hD0eq]
        exact (hunit.mul_left_dvd).mpr hD
      obtain ⟨Q2, hQ2⟩ := hD0dvd
      have hD0ne : D0 ≠ 0 := by
        rw [hD0eq]
        exact mul_ne_zero hunit.ne_zero (mul_ne_zero (X_sub_C_ne_zero r) (X_sub_C_ne_zero _))
      have hD0deg : D0.natDegree = 2 := by
        rw [hD0eq, natDegree_C_mul (neg_ne_zero.mpr hr0),
          natDegree_mul (X_sub_C_ne_zero r) (X_sub_C_ne_zero _), natDegree_X_sub_C,
          natDegree_X_sub_C]
      have hQ2ne : Q2 ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hQ2
        exact hQ0 hQ2
      have hQ2d : Q2.natDegree ≤ 2 * N := by
        have := natDegree_mul hD0ne hQ2ne
        rw [← hQ2, hnd, hD0deg] at this
        omega
      have hp0d : p0.natDegree ≤ 1 := by rw [hp0, natDegree_X_sub_C]
      have hD0r : reflect 2 D0 = D0 := by
        have hrd : (reflect 1 p0).natDegree ≤ 1 :=
          natDegree_reflect_le.trans (max_le le_rfl hp0d)
        have h := reflect_mul p0 (reflect 1 p0) hp0d hrd
        rw [reflect_reflect] at h
        rw [hD0, h, mul_comm]
      have hQ2r : reflect (2 * N) Q2 = Q2 := by
        have h := reflect_mul D0 Q2 (F := 2) (G := 2 * N) (by rw [hD0deg]) hQ2d
        rw [← hQ2, show 2 + 2 * N = 2 * (N + 1) by ring, hQr, hD0r] at h
        rw [hQ2] at h
        exact (mul_left_cancel₀ hD0ne h).symm
      obtain ⟨p, hpd, hp⟩ := ih Q2 hQ2d hQ2r
      refine ⟨p0 * p, (natDegree_mul_le).trans (by omega), ?_⟩
      have h := reflect_mul p0 p (F := 1) (G := N) hp0d hpd
      rw [show 1 + N = N + 1 by ring] at h
      rw [h, hQ2, ← hp, hD0]
      ring

/-- The palindromic polynomial with coefficients a_n, ..., a_1, a_0, a_1, ..., a_n. -/
noncomputable def palin (n : ℕ) (a : ℕ → K) : K[X] :=
  ∑ k ∈ Finset.range (2 * n + 1), C (a (if n ≤ k then k - n else n - k)) * X ^ k

theorem coeff_palin (n : ℕ) (a : ℕ → K) (k : ℕ) :
    (palin n a).coeff k = if k ≤ 2 * n then a (if n ≤ k then k - n else n - k) else 0 := by
  rw [palin, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs <;> first | rfl | omega

theorem natDegree_palin (n : ℕ) (a : ℕ → K) : (palin n a).natDegree ≤ 2 * n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_palin, if_neg (by omega)]

theorem reflect_palin (n : ℕ) (a : ℕ → K) : reflect (2 * n) (palin n a) = palin n a := by
  ext i
  rw [coeff_reflect, coeff_palin, coeff_palin]
  by_cases hi : i ≤ 2 * n
  · rw [revAt_le hi, if_pos (by omega), if_pos hi]
    congr 1
    split_ifs <;> omega
  · rw [revAt_eq_self_of_lt (by omega)]

theorem coeff_mul_reflect (n j : ℕ) (hj : j ≤ n) (p : K[X]) (hp : p.natDegree ≤ n) :
    (p * reflect n p).coeff (n + j) =
      ∑ i ∈ Finset.range (n + 1 - j), p.coeff i * p.coeff (i + j) := by
  have hz : ∀ m, n < m → p.coeff m = 0 := fun m hm =>
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hm)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun u v => p.coeff u * (reflect n p).coeff v)]
  rw [show (n + j).succ = j + (n + 1) by omega, Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range j, p.coeff x * (reflect n p).coeff (n + j - x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_range] at hx
    rw [coeff_reflect, revAt_eq_self_of_lt (by omega), hz (n + j - x) (by omega), mul_zero]
  rw [h1, zero_add, show Finset.range (n + 1) = Finset.range ((n + 1 - j) + j) by
    congr 1; omega, Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range j, p.coeff (j + (n + 1 - j + x)) *
      (reflect n p).coeff (n + j - (j + (n + 1 - j + x))) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [hz _ (by omega), zero_mul]
  rw [h2, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [coeff_reflect, revAt_le (by omega), mul_comm, add_comm j i]
  congr 2
  omega

theorem solution_aux (K : Type) [Field K] [IsAlgClosed K] (hK : ringChar K ≠ 2) (n : ℕ)
    (a : ℕ → K) : ∃ c : ℕ → K, ∀ j, j ≤ n →
      ∑ i ∈ Finset.range (n + 1 - j), c i * c (i + j) = a j := by
  obtain ⟨p, hpd, hp⟩ := key (Ring.two_ne_zero hK) n (palin n a) (natDegree_palin n a)
    (reflect_palin n a)
  refine ⟨p.coeff, fun j hj => ?_⟩
  rw [← coeff_mul_reflect n j hj p hpd, hp, coeff_palin, if_pos (by omega), if_pos (by omega)]
  congr 1
  omega

end OMA.P396132

theorem OMA.solution : type_of% @OMA.S_mo_396132.main := by
  intro K _ _ hK n a
  exact OMA.P396132.solution_aux K hK n a
