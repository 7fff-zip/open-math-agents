import OMAStatements.S_mo_249291
import Mathlib

open scoped InnerProductSpace

private lemma mem_ball_iff {m : ℕ} {z c : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} (hz : ‖z‖ = 1)
    (hr : 0 ≤ r) : ‖z - c‖ ≤ r ↔ (1 + ‖c‖ ^ 2 - r ^ 2) / 2 ≤ ⟪z, c⟫_ℝ := by
  rw [← sq_le_sq₀ (norm_nonneg _) hr, norm_sub_sq_real, hz]
  constructor <;> intro h <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_249291.main := by
  rintro m hm c r ⟨e, he⟩ x ⟨hx1, hxr⟩ y ⟨hy1, hyr⟩ α β hα hβ hw
  have hr : 0 ≤ r := (norm_nonneg _).trans hxr
  have htx := (mem_ball_iff hx1 hr).mp hxr
  have hty := (mem_ball_iff hy1 hr).mp hyr
  rcases le_or_gt 0 ((1 + ‖c‖ ^ 2 - r ^ 2) / 2) with ht | ht
  · have hwpos : 0 < ‖α • x + β • y‖ := norm_pos_iff.mpr hw
    have hz1 : ‖‖α • x + β • y‖⁻¹ • (α • x + β • y)‖ = 1 := norm_smul_inv_norm hw
    refine ⟨hz1, (mem_ball_iff hz1 hr).mpr ?_⟩
    have hwn : ‖α • x + β • y‖ ≤ α + β := by
      simpa [norm_smul, hx1, hy1, abs_of_nonneg hα, abs_of_nonneg hβ] using
        norm_add_le (α • x) (β • y)
    rw [real_inner_smul_left, le_inv_mul_iff₀ hwpos, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
    nlinarith
  · exfalso
    let e0 : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
    let i1 : Fin (m + 1) := ⟨1, by omega⟩
    let e1 : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single i1 1
    obtain ⟨u, hu0, hue⟩ : ∃ u : EuclideanSpace ℝ (Fin (m + 1)), u ≠ 0 ∧ ⟪u, e⟫_ℝ = 0 := by
      by_cases h0 : ⟪e0, e⟫_ℝ = 0
      · exact ⟨e0, by simp [e0], h0⟩
      · refine ⟨⟪e1, e⟫_ℝ • e0 - ⟪e0, e⟫_ℝ • e1, fun h => h0 ?_, ?_⟩
        · have := congrArg (⟪·, e1⟫_ℝ) h
          simp [e0, e1, i1, inner_sub_left, real_inner_smul_left,
            EuclideanSpace.inner_single_left, Fin.ext_iff] at this h0
          exact absurd this h0
        · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]; ring
    let z := ‖u‖⁻¹ • u
    have hz1 : ‖z‖ = 1 := norm_smul_inv_norm hu0
    have hze : ⟪z, e⟫_ℝ = 0 := by simp [z, real_inner_smul_left, hue]
    rcases le_total 0 ⟪z, c⟫_ℝ with hzc | hzc
    · linarith [he z hz1 ((mem_ball_iff hz1 hr).mpr (ht.le.trans hzc))]
    · have hz' : ‖-z‖ = 1 := by simpa using hz1
      have hzc' : (1 + ‖c‖ ^ 2 - r ^ 2) / 2 ≤ ⟪-z, c⟫_ℝ := by rw [inner_neg_left]; linarith
      have := he (-z) hz' ((mem_ball_iff hz' hr).mpr hzc')
      rw [inner_neg_left, hze] at this
      linarith
