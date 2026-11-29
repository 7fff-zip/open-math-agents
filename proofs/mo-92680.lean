import OMAStatements.S_mo_92680

namespace OMA.P_mo_92680

/-- The exponent `1 / (n + 1)`. -/
noncomputable def e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma e_pos (n : ℕ) : 0 < e n := by unfold e; positivity

/-- The approximants `(1 / (n + 1)) * (1 + z) ^ (-1 / (n + 1))`. -/
noncomputable def g (n : ℕ) (z : ℂ) : ℂ :=
  (((n : ℂ) + 1)⁻¹) * (1 + z) ^ (((-e n : ℝ)) : ℂ)

lemma one_le_norm {z : ℂ} (hz : 0 ≤ z.re) : 1 ≤ ‖1 + z‖ := by
  have h1 : (1 + z).re = 1 + z.re := by simp
  have h2 := Complex.re_le_norm (1 + z)
  linarith

lemma ne_zero' {z : ℂ} (hz : 0 ≤ z.re) : 1 + z ≠ 0 := by
  intro h
  have := one_le_norm hz
  rw [h, norm_zero] at this
  linarith

lemma norm_g (n : ℕ) {z : ℂ} : ‖g n z‖ = ((n : ℝ) + 1)⁻¹ * ‖1 + z‖ ^ (-e n) := by
  unfold g
  rw [norm_mul, Complex.norm_cpow_real, norm_inv]
  congr 2
  have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

lemma diff_g (n : ℕ) {z : ℂ} (hz : 0 ≤ z.re) : DifferentiableAt ℂ (g n) z := by
  unfold g
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.cpow_const (differentiableAt_const _ |>.add differentiableAt_id)
  rw [Complex.mem_slitPlane_iff]
  left
  show 0 < (1 + z).re
  have : (1 + z).re = 1 + z.re := by simp
  linarith

lemma g_le (n : ℕ) {z : ℂ} (hz : 0 ≤ z.re) : ‖g n z‖ ≤ ((n : ℝ) + 1)⁻¹ := by
  rw [norm_g]
  have h1 : ‖1 + z‖ ^ (-e n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_norm hz) (by linarith [e_pos n])
  have h2 : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  nlinarith

lemma g_decay (n : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖g n z‖ ≤ (((n : ℝ) + 1)⁻¹ * 3 ^ e n) * (1 + ‖z‖) ^ (-e n) := by
  rw [norm_g, mul_assoc]
  gcongr
  have hn1 := one_le_norm hz
  have hb : 1 + ‖z‖ ≤ 3 * ‖1 + z‖ := by
    have := norm_sub_le (1 + z) 1
    simp only [add_sub_cancel_left, norm_one] at this
    linarith
  have hpos : 0 < (1 + ‖z‖) / 3 := by positivity
  calc ‖1 + z‖ ^ (-e n) ≤ ((1 + ‖z‖) / 3) ^ (-e n) :=
        Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith [e_pos n])
    _ = 3 ^ e n * (1 + ‖z‖) ^ (-e n) := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
        field_simp

end OMA.P_mo_92680

open OMA.P_mo_92680 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92680.main) := by
  intro h
  have hA : ∀ n, DifferentiableOn ℂ (g n) {z | 0 < z.re} ∧ ContinuousOn (g n) {z | 0 ≤ z.re} ∧
      ∃ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∀ z : ℂ, 0 ≤ z.re → ‖g n z‖ ≤ M * (1 + ‖z‖) ^ (-ε) := by
    intro n
    refine ⟨fun z hz => (diff_g n (le_of_lt hz)).differentiableWithinAt,
      fun z hz => (diff_g n hz).continuousAt.continuousWithinAt,
      e n, e_pos n, ((n : ℝ) + 1)⁻¹ * 3 ^ e n, by positivity, fun z hz => g_decay n hz⟩
  have h0 : DifferentiableOn ℂ (fun _ : ℂ => (0 : ℂ)) {z | 0 < z.re} ∧
      ContinuousOn (fun _ : ℂ => (0 : ℂ)) {z | 0 ≤ z.re} ∧
      ∃ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∀ z : ℂ, 0 ≤ z.re →
        ‖(fun _ : ℂ => (0 : ℂ)) z‖ ≤ M * (1 + ‖z‖) ^ (-ε) := by
    refine ⟨differentiableOn_const _, continuousOn_const, 1, one_pos, 1, one_pos, fun z _ => ?_⟩
    simp only [norm_zero]
    positivity
  have hT : TendstoUniformlyOn g (fun _ : ℂ => (0 : ℂ)) Filter.atTop {z | 0 < z.re} := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn z hz => ?_⟩
    rw [dist_comm, dist_zero_right]
    have h1 := g_le n (le_of_lt hz)
    have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
      rw [one_div]
      gcongr
    linarith
  obtain ⟨ε, hε, M, hM, hb⟩ := h _ g h0 hA hT
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  set δ := ε - e n with hδ
  have hδpos : 0 < δ := by simp only [hδ, e]; linarith
  set A : ℝ := M * ((n : ℝ) + 1) + 1 with hA'
  have hApos : 0 < A := by positivity
  set y : ℝ := A ^ δ⁻¹ with hy
  have hypos : 0 < y := Real.rpow_pos_of_pos hApos _
  have hy1 : 1 ≤ y := Real.one_le_rpow (by nlinarith) (by positivity)
  have hyδ : y ^ δ = A := Real.rpow_inv_rpow hApos.le hδpos.ne'
  have key := hb n (((y - 1 : ℝ)) : ℂ) (by simp; linarith)
  have hz1 : ‖(1 : ℂ) + (((y - 1 : ℝ)) : ℂ)‖ = y := by
    rw [show (1 : ℂ) + (((y - 1 : ℝ)) : ℂ) = ((y : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hypos]
  have hz2 : 1 + ‖(((y - 1 : ℝ)) : ℂ)‖ = y := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    ring
  rw [norm_g, hz1, hz2] at key
  have hsplit : y ^ (-e n) = y ^ δ * y ^ (-ε) := by
    rw [← Real.rpow_add hypos]
    congr 1
    simp only [hδ]
    ring
  rw [hsplit, hyδ] at key
  have hP : 0 < y ^ (-ε) := Real.rpow_pos_of_pos hypos _
  have hc : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  have hcA : ((n : ℝ) + 1)⁻¹ * A = M + ((n : ℝ) + 1)⁻¹ := by
    simp only [hA']
    field_simp
  have : ((n : ℝ) + 1)⁻¹ * (A * y ^ (-ε)) = (M + ((n : ℝ) + 1)⁻¹) * y ^ (-ε) := by
    rw [← hcA]; ring
  rw [this] at key
  nlinarith
