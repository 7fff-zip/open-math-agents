import OMAStatements.S_mo_419622

-- Disproof for MathOverflow 419622: Φ_ε(x) = ε sin(x₀/ε) on ℝ² (d = 1) is bounded with bounded
-- gradient and tends to 0 uniformly, but ∂₀Φ_ε(0) = 1 for every ε, so ∇Φ_ε(0) does not tend to 0.

namespace OMA.P419622
open Filter Topology OMA.S_mo_419622

abbrev E := EuclideanSpace ℝ (Fin (2 * 1))

/-- `Φ_ε(x) = ε sin(x₀ / ε)`. -/
noncomputable def Φ (ε : ℝ) (x : E) : ℝ := ε * Real.sin (x 0 / ε)

noncomputable def L (ε : ℝ) (x : E) : E →L[ℝ] ℝ :=
  ε • Real.cos (x 0 / ε) • ε⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (2 * 1))

theorem hasFDerivAt_Φ (ε : ℝ) (x : E) : HasFDerivAt (Φ ε) (L ε x) x := by
  have h0 : HasFDerivAt (fun y : E => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (2 * 1))) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (2 * 1))).hasFDerivAt (x := x)
  have h1 : HasFDerivAt (fun y : E => y 0 / ε) (ε⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (2 * 1))) x := by
    simpa [div_eq_mul_inv, mul_comm] using h0.mul_const ε⁻¹
  have h2 := (Real.hasDerivAt_sin (x 0 / ε)).comp_hasFDerivAt x h1
  have h3 := h2.const_mul ε
  exact h3

theorem L_apply (ε : ℝ) (hε : ε ≠ 0) :
    L ε 0 (EuclideanSpace.single (0 : Fin (2 * 1)) 1) = 1 := by
  simp [L, hε]

theorem L_norm (ε : ℝ) (hε : 0 < ε) (x : E) : ‖L ε x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  simp only [L, ContinuousLinearMap.smul_apply, PiLp.proj_apply, smul_eq_mul, one_mul]
  rw [show ε * (Real.cos (x 0 / ε) * (ε⁻¹ * v 0)) = Real.cos (x 0 / ε) * v 0 by field_simp,
    norm_mul]
  calc ‖Real.cos (x 0 / ε)‖ * ‖v 0‖ ≤ 1 * ‖v 0‖ := by
        gcongr; rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    _ ≤ ‖v‖ := by rw [one_mul]; exact PiLp.norm_apply_le v 0

end OMA.P419622

open Filter Topology OMA.P419622 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419622.main) := by
  intro H
  have h := H 1 le_rfl Φ 0 (fun ε _ x => (hasFDerivAt_Φ ε x).differentiableAt)
    (differentiable_const 0)
    ⟨1, fun ε hε x => by
      unfold Φ
      rw [abs_mul, abs_of_pos hε.1]
      calc ε * |Real.sin (x 0 / ε)| ≤ ε * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hε.1.le
        _ ≤ 1 := by linarith [hε.2]⟩
    ⟨1, fun ε hε x => by rw [(hasFDerivAt_Φ ε x).fderiv]; exact L_norm ε hε.1 x⟩
    (fun x => by
      simp only [Pi.zero_apply]
      have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id.tendsto 0)
      refine squeeze_zero_norm (fun ε => ?_) (hε.norm.trans (by simp))
      unfold Φ
      rw [norm_mul]
      calc ‖ε‖ * ‖Real.sin (x 0 / ε)‖ ≤ ‖ε‖ * 1 :=
            mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
              (norm_nonneg _)
        _ = ‖ε‖ := mul_one _)
    0
  have hev := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin (2 * 1)) (1 : ℝ))
    |>.continuous.tendsto _).comp h
  have h1 : (fun ε => (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single (0 : Fin (2 * 1)) (1 : ℝ))) (fderiv ℝ (Φ ε) 0)) =ᶠ[𝓝[>] 0]
      fun _ => (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [ContinuousLinearMap.apply_apply]
    rw [(hasFDerivAt_Φ ε 0).fderiv]
    exact L_apply ε (ne_of_gt hε)
  have h2 := tendsto_nhds_unique ((tendsto_congr' h1).1 hev) tendsto_const_nhds
  simp at h2
