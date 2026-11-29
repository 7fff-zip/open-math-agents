import OMAStatements.S_oeis_a156170

open scoped BigOperators Topology
open Filter
open OMA.S_oeis_a156170

namespace A156170

private lemma coeff_nonneg (f : ℕ → ℚ) (hf : ∀ n, 0 ≤ f n) (j n : ℕ) :
    0 ≤ powerCoeff f j n := by
  induction j generalizing n with
  | zero => simp [powerCoeff]; split <;> norm_num
  | succ j ih =>
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hf k) (ih (n - k))

private lemma coeff_zero (f : ℕ → ℚ) (hf : f 0 = 0) {j n : ℕ} (h : n < j) :
    powerCoeff f j n = 0 := by
  induction j generalizing n with
  | zero => omega
  | succ j ih =>
    rw [powerCoeff]
    apply Finset.sum_eq_zero
    intro k hk
    have hkn := Finset.mem_range.mp hk
    by_cases h0 : k = 0
    · simp [h0, hf]
    · rw [ih (by omega : n - k < j), mul_zero]

private lemma inner_nonneg (m k : ℕ) : 0 ≤ innerCoeff m k := by
  unfold innerCoeff
  split <;> positivity

private lemma log_nonneg (n : ℕ) : 0 ≤ logCoeff n := by
  exact Finset.sum_nonneg fun m _ =>
    div_nonneg (coeff_nonneg (innerCoeff m) (inner_nonneg m) m n) (by positivity)

private lemma log_zero : logCoeff 0 = 0 := by simp [logCoeff]

private lemma nat_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private lemma inner_bound (m k : ℕ) : innerCoeff m k ≤ (2 : ℚ) ^ (m * (k - 1)) := by
  by_cases h : k = 0
  · simp [h, innerCoeff]
  have hk : k ≤ 2 ^ (k - 1) := by
    have := nat_le_two_pow (k - 1)
    rwa [show k - 1 + 1 = k by omega] at this
  have hq : (k : ℚ) ≤ (2 : ℚ) ^ (k - 1) := by exact_mod_cast hk
  simpa [innerCoeff, h, ← pow_mul, Nat.mul_comm] using (pow_le_pow_left₀ (by positivity) hq m)

private lemma geom (n : ℕ) :
    (∑ k ∈ Finset.range n, (2 : ℚ) ^ (n - (k + 1))) ≤ (2 : ℚ) ^ n := by
  have heq : (∑ k ∈ Finset.range n, (2 : ℚ) ^ (n - (k + 1))) =
      ∑ k ∈ Finset.range n, (2 : ℚ) ^ (n - 1 - k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have := Finset.mem_range.mp hk
    congr 1
    omega
  rw [heq, Finset.sum_range_reflect]
  clear heq
  have h : (∑ k ∈ Finset.range n, (2 : ℚ) ^ k) + 1 = (2 : ℚ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith
  linarith

private lemma convolution_bound {f : ℕ → ℚ} (hf : f 0 = 0) {j n e : ℕ}
    (hle : ∀ k < n, f (k + 1) * powerCoeff f j (n - (k + 1)) ≤
      (2 : ℚ) ^ e * (2 : ℚ) ^ (n - (k + 1))) :
    powerCoeff f (j + 1) n ≤ (2 : ℚ) ^ (e + n) := by
  rw [powerCoeff, Finset.sum_range_succ', hf, zero_mul, add_zero, pow_add]
  calc
    _ ≤ ∑ k ∈ Finset.range n, (2 : ℚ) ^ e * (2 : ℚ) ^ (n - (k + 1)) :=
      Finset.sum_le_sum fun k hk => hle k (Finset.mem_range.mp hk)
    _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact geom n

private lemma inner_power_bound (m j n : ℕ) :
    powerCoeff (innerCoeff m) j n ≤ (2 : ℚ) ^ (m * (n - j) + n) := by
  induction j generalizing n with
  | zero =>
    unfold powerCoeff
    split
    · subst n; simp
    · positivity
  | succ j ih =>
    apply convolution_bound (by simp [innerCoeff])
    intro k hk
    by_cases hj : j ≤ n - (k + 1)
    · calc
        _ ≤ (2 : ℚ) ^ (m * (k + 1 - 1)) *
            (2 : ℚ) ^ (m * (n - (k + 1) - j) + (n - (k + 1))) :=
          mul_le_mul (inner_bound m (k + 1)) (ih _) (coeff_nonneg _ (inner_nonneg m) _ _)
            (by positivity)
        _ = _ := by
          rw [← pow_add, ← pow_add, ← add_assoc, ← Nat.mul_add]
          rw [show k + 1 - 1 + (n - (k + 1) - j) = n - (j + 1) by omega]
    · rw [coeff_zero _ (by simp [innerCoeff]) (by omega : n - (k + 1) < j), mul_zero]
      positivity

private def exponent (n : ℕ) : ℕ := n * n / 4

private lemma exponent_add (p q : ℕ) : exponent p + exponent q ≤ exponent (p + q) := by
  unfold exponent
  apply Nat.div_add_div_le_add_div.trans
  apply Nat.div_le_div_right
  nlinarith

private lemma log_upper (n : ℕ) : logCoeff n ≤ (2 : ℚ) ^ (exponent n + 2 * n) := by
  unfold logCoeff
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 n, (2 : ℚ) ^ (exponent n + n) := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hm, hmn⟩ := Finset.mem_Icc.mp hm
      have hmid : (1 : ℚ) ≤ m := by exact_mod_cast hm
      have hmax : m * (n - m) ≤ exponent n := by
        unfold exponent
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).2
        have he := Nat.sub_add_cancel hmn
        nlinarith [sq_nonneg ((m : ℤ) - ((n - m : ℕ) : ℤ))]
      calc
        _ ≤ powerCoeff (innerCoeff m) m n :=
          div_le_self (coeff_nonneg _ (inner_nonneg m) _ _) hmid
        _ ≤ _ := (inner_power_bound m m n).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show n + 1 - 1 = n by omega]
      rw [show exponent n + 2 * n = n + (exponent n + n) by omega,
        pow_add (2 : ℚ) n (exponent n + n)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Nat.le_succ n).trans (nat_le_two_pow n)

private lemma log_power_upper (j n : ℕ) :
    powerCoeff logCoeff j n ≤ (2 : ℚ) ^ (exponent n + 2 * n + n) := by
  induction j generalizing n with
  | zero =>
    unfold powerCoeff
    split
    · subst n; simp [exponent]
    · positivity
  | succ j ih =>
    apply convolution_bound log_zero
    intro k hk
    calc
      _ ≤ (2 : ℚ) ^ (exponent (k + 1) + 2 * (k + 1)) *
          (2 : ℚ) ^ (exponent (n - (k + 1)) + 2 * (n - (k + 1)) + (n - (k + 1))) :=
        mul_le_mul (log_upper _) (ih _) (coeff_nonneg _ log_nonneg _ _) (by positivity)
      _ ≤ _ := by
        rw [← pow_add, ← pow_add]
        apply pow_le_pow_right₀ (by norm_num)
        have he := exponent_add (k + 1) (n - (k + 1))
        rw [show k + 1 + (n - (k + 1)) = n by omega] at he
        omega

private lemma a_upper (n : ℕ) : a n ≤ (2 : ℚ) ^ (exponent n + 4 * n) := by
  unfold a
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), (2 : ℚ) ^ (exponent n + 2 * n + n) := by
      apply Finset.sum_le_sum
      intro j _
      have hj : (1 : ℚ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
      exact (div_le_self (coeff_nonneg _ log_nonneg _ _) hj).trans (log_power_upper j n)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      rw [show exponent n + 4 * n = n + (exponent n + 2 * n + n) by omega,
        pow_add (2 : ℚ) n (exponent n + 2 * n + n)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast nat_le_two_pow n

private lemma coeff_one (f : ℕ → ℚ) (n : ℕ) : powerCoeff f 1 n = f n := by
  rw [powerCoeff]
  rw [Finset.sum_eq_single n]
  · simp [powerCoeff]
  · intro k hk hne
    have hkn := Finset.mem_range.mp hk
    simp [powerCoeff, show n - k ≠ 0 by omega]
  · simp

private lemma inner_power_lower (m j n : ℕ) (h : 2 * (j + 1) ≤ n) :
    (2 : ℚ) ^ (m * (j + 1)) ≤ powerCoeff (innerCoeff m) (j + 1) n := by
  induction j generalizing n with
  | zero =>
    rw [coeff_one]
    have hn : (2 : ℚ) ≤ n := by exact_mod_cast h
    simpa [innerCoeff, show n ≠ 0 by omega] using pow_le_pow_left₀ (by norm_num) hn m
  | succ j ih =>
    rw [powerCoeff]
    have hh := ih (n - 2) (by omega)
    calc
      _ = (2 : ℚ) ^ m * (2 : ℚ) ^ (m * (j + 1)) := by rw [Nat.mul_succ, pow_add, mul_comm]
      _ ≤ innerCoeff m 2 * powerCoeff (innerCoeff m) (j + 1) (n - 2) := by
        norm_num [innerCoeff]
        gcongr
      _ ≤ _ := Finset.single_le_sum (f := fun k => innerCoeff m k *
          powerCoeff (innerCoeff m) (j + 1) (n - k))
        (fun k _ => mul_nonneg (inner_nonneg m k) (coeff_nonneg _ (inner_nonneg m) _ _))
        (Finset.mem_range.mpr (by omega))

private lemma coeff_lower (n : ℕ) (hn : 2 ≤ n) :
    (2 : ℚ) ^ ((n / 2) * (n / 2) - n / 2) ≤ a n := by
  let m := n / 2
  have hm : 1 ≤ m := by omega
  have hmn : m ≤ n := by omega
  have hpow : (2 : ℚ) ^ (m * m) ≤ powerCoeff (innerCoeff m) m n := by
    have he := inner_power_lower m (m - 1) n (by omega)
    rwa [show m - 1 + 1 = m by omega] at he
  have hlog : (2 : ℚ) ^ (m * m - m) ≤ logCoeff n := by
    have hmp : (0 : ℚ) < m := by positivity
    have hmul : (m : ℚ) ≤ (2 : ℚ) ^ m := by
      exact_mod_cast (Nat.le_succ m).trans (nat_le_two_pow m)
    unfold logCoeff
    calc
      _ ≤ powerCoeff (innerCoeff m) m n / (m : ℚ) := by
        apply (le_div_iff₀ hmp).2
        calc
          _ ≤ (2 : ℚ) ^ (m * m - m) * (2 : ℚ) ^ m := by gcongr
          _ = (2 : ℚ) ^ (m * m) := by
            rw [← pow_add, Nat.sub_add_cancel]
            exact Nat.le_mul_self _
          _ ≤ _ := hpow
      _ ≤ _ := Finset.single_le_sum
        (f := fun k => powerCoeff (innerCoeff k) k n / (k : ℚ))
        (fun k _ => div_nonneg (coeff_nonneg _ (inner_nonneg k) _ _) (by positivity))
        (Finset.mem_Icc.mpr ⟨hm, hmn⟩)
  apply hlog.trans
  unfold a
  calc
    logCoeff n = powerCoeff logCoeff 1 n / ((1 : ℕ).factorial : ℚ) := by simp [coeff_one]
    _ ≤ _ := Finset.single_le_sum
      (f := fun i => powerCoeff logCoeff i n / (i.factorial : ℚ))
      (fun i _ => div_nonneg (coeff_nonneg _ log_nonneg _ _) (by positivity))
      (Finset.mem_range.mpr (by omega : 1 < n + 1))

private lemma lower_exponent (n : ℕ) :
    (n : ℝ) ^ 2 / 4 - 2 * n ≤ (((n / 2) * (n / 2) - n / 2 : ℕ) : ℝ) := by
  let m := n / 2
  change (n : ℝ) ^ 2 / 4 - 2 * n ≤ ((m * m - m : ℕ) : ℝ)
  rw [Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  have h : n = 2 * m ∨ n = 2 * m + 1 := by omega
  rcases h with h | h
  · have hr : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast h
    rw [hr]
    nlinarith [show (0 : ℝ) ≤ m by positivity]
  · have hr : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast h
    rw [hr]
    nlinarith [show (0 : ℝ) ≤ m by positivity]

private lemma upper_exponent (n : ℕ) : (exponent n : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
  rw [sq]
  exact_mod_cast Nat.div_mul_le_self (n * n) 4

private lemma ratio_bounds (n : ℕ) (hn : 2 ≤ n) :
    1 - 8 / (n : ℝ) ≤ Real.log (a n : ℝ) / ((n : ℝ) ^ 2 * Real.log 2 / 4) ∧
    Real.log (a n : ℝ) / ((n : ℝ) ^ 2 * Real.log 2 / 4) ≤ 1 + 16 / (n : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdenom : 0 < (n : ℝ) ^ 2 * Real.log 2 / 4 := by positivity
  have hl : (2 : ℝ) ^ ((n / 2) * (n / 2) - n / 2) ≤ (a n : ℝ) := by
    exact_mod_cast coeff_lower n hn
  have hu : (a n : ℝ) ≤ (2 : ℝ) ^ (exponent n + 4 * n) := by exact_mod_cast a_upper n
  have hpos : (0 : ℝ) < (a n : ℝ) := (by positivity : (0 : ℝ) < 2 ^ ((n / 2) * (n / 2) - n / 2)).trans_le hl
  have hll := Real.log_le_log (by positivity) hl
  have hlu := Real.log_le_log hpos hu
  rw [Real.log_pow] at hll hlu
  push_cast at hlu
  constructor
  · apply (le_div_iff₀ hdenom).2
    calc
      _ = ((n : ℝ) ^ 2 / 4 - 2 * n) * Real.log 2 := by field_simp; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (lower_exponent n) hlog.le).trans hll
  · apply (div_le_iff₀ hdenom).2
    calc
      _ ≤ ((n : ℝ) ^ 2 / 4 + 4 * n) * Real.log 2 := hlu.trans
        (mul_le_mul_of_nonneg_right (by linarith [upper_exponent n]) hlog.le)
      _ = _ := by field_simp; ring

theorem convergence : type_of% @OMA.S_oeis_a156170.main := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => 1 - 8 / (n : ℝ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub (h.const_mul 8)
  have hu : Tendsto (fun n : ℕ => 1 + 16 / (n : ℝ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add (h.const_mul 16)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop 2] with n hn using (ratio_bounds n hn).1
  · filter_upwards [eventually_ge_atTop 2] with n hn using (ratio_bounds n hn).2

end A156170

theorem OMA.solution : type_of% @OMA.S_oeis_a156170.main := by
  exact A156170.convergence

