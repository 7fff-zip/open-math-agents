import OMAStatements.S_mo_235293
import Mathlib

namespace OMA.P235293

open OMA.S_mo_235293 Manifold Bundle Set Filter Topology
open scoped ENNReal ContDiff

abbrev P := EuclideanSpace ℝ (Fin 2)

noncomputable def e0 : P := EuclideanSpace.single 0 1
noncomputable def e1 : P := EuclideanSpace.single 1 1
noncomputable def p0 : P →L[ℝ] ℝ := EuclideanSpace.proj 0
noncomputable def p1 : P →L[ℝ] ℝ := EuclideanSpace.proj 1

noncomputable def F (x : ℝ) : P := x • e0 + expNegInvGlue x • e1

theorem p0F (x : ℝ) : p0 (F x) = x := by simp [p0, F, e0, e1]
theorem p1F (x : ℝ) : p1 (F x) = expNegInvGlue x := by simp [p1, F, e0, e1]

theorem F_contDiff : ContDiff ℝ ∞ F := by
  unfold F
  exact (contDiff_id.smul contDiff_const).add (expNegInvGlue.contDiff.smul contDiff_const)

theorem F_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, P) ∞ F := contMDiff_iff_contDiff.2 F_contDiff

theorem F_emb : Topology.IsEmbedding F :=
  Function.LeftInverse.isEmbedding (f := p0) (fun x => p0F x) p0.continuous
    F_contDiff.continuous

theorem F_imm (x : ℝ) : Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, P) F x) := by
  rw [mfderiv_eq_fderiv]
  have hd : DifferentiableAt ℝ F x := (F_contDiff.differentiable (by simp)) x
  have h := p0.hasFDerivAt.comp x hd.hasFDerivAt
  have hc : (p0 ∘ F) = id := funext p0F
  rw [hc] at h
  have hu := h.unique (hasFDerivAt_id x)
  intro v w hvw
  have := congrArg p0 hvw
  have hv : p0 (fderiv ℝ F x v) = v := congrArg (fun L : ℝ →L[ℝ] ℝ => L v) hu
  have hw : p0 (fderiv ℝ F x w) = w := congrArg (fun L : ℝ →L[ℝ] ℝ => L w) hu
  exact hv.symm.trans (this.trans hw)

theorem F_zero : F 0 = 0 := by simp [F, expNegInvGlue.zero_of_nonpos le_rfl]

theorem F_neg {x : ℝ} (hx : x ≤ 0) : F x = x • e0 := by
  simp [F, expNegInvGlue.zero_of_nonpos hx]

theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]

theorem rdist (x y : P) : riemannianEDist 𝓘(ℝ, P) x y = edist x y :=
  (IsRiemannianManifold.out x y).symm

theorem pathELength_lineMap (x y : P) :
    pathELength 𝓘(ℝ, P) (ContinuousAffineMap.lineMap (R := ℝ) x y) 0 1 = edist x y := by
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  simp only [mfderivWithin_eq_fderivWithin, enorm_tangentSpace_vectorSpace]
  exact lintegral_fderiv_lineMap_eq_edist

/-- Upper bound on the flat side. -/
theorem sub_le_flat {c : ℝ} (hc : c ≤ 0) :
    subDist 𝓘(ℝ, P) 𝓘(ℝ, ℝ) F 0 c ≤ edist (F 0) (F c) := by
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun t : ℝ => c * t) (Icc 0 1) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact (contDiff_const.mul contDiff_id).contDiffOn
  have heq : EqOn (F ∘ fun t : ℝ => c * t) (ContinuousAffineMap.lineMap (R := ℝ) (F 0) (F c))
      (Icc 0 1) := by
    intro t ht
    have h1 : c * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc ht.1
    simp only [Function.comp_apply, F_neg h1, F_neg hc, F_zero, ContinuousAffineMap.coe_lineMap_eq]
    simp [AffineMap.lineMap_apply, smul_smul, mul_comm]
  unfold subDist
  refine iInf_le_of_le (fun t : ℝ => c * t) (iInf_le_of_le (by simp) (iInf_le_of_le (by simp)
    (iInf_le_of_le hs ?_)))
  rw [pathELength_congr heq, pathELength_lineMap]

theorem g_pos {x : ℝ} (hx : 0 < x) : expNegInvGlue x = Real.exp (-x⁻¹) := by
  simp [expNegInvGlue, not_le.2 hx]

/-- Strict triangle inequality through the point F (h/2) on the curved side. -/
theorem strict_tri {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    ‖F h‖ < ‖F (h / 2)‖ + ‖F h - F (h / 2)‖ := by
  have hsum : F (h / 2) + (F h - F (h / 2)) = F h := by abel
  have key := norm_add_lt_of_not_sameRay (x := F (h / 2)) (y := F h - F (h / 2)) ?_
  · rwa [hsum] at key
  intro hr
  have hx : F (h / 2) ≠ 0 := by
    intro hz; have := congrArg p0 hz; rw [p0F] at this; simp at this; linarith
  have hy : F h - F (h / 2) ≠ 0 := by
    intro hz; have := congrArg p0 hz; rw [map_sub, p0F, p0F] at this; simp at this; linarith
  obtain ⟨r1, r2, hr1, hr2, hrr⟩ := hr.exists_pos hx hy
  have e0' := congrArg p0 hrr
  have e1' := congrArg p1 hrr
  simp only [map_smul, map_sub, p0F, p1F, smul_eq_mul] at e0' e1'
  have hr12 : r1 = r2 := by
    have : (r1 - r2) * (h / 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  subst hr12
  have hg : expNegInvGlue h = 2 * expNegInvGlue (h / 2) := by
    have := mul_left_cancel₀ hr1.ne' e1'; linarith
  rw [g_pos h0, g_pos (by linarith)] at hg
  have hinv : (h / 2)⁻¹ = h⁻¹ + h⁻¹ := by field_simp; ring
  rw [hinv, neg_add, Real.exp_add] at hg
  have hpos : 0 < Real.exp (-h⁻¹) := Real.exp_pos _
  have h2 : Real.exp (-h⁻¹) * 2 = 1 := by
    have : Real.exp (-h⁻¹) * (1 - 2 * Real.exp (-h⁻¹)) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  have hgt : 1 < h⁻¹ := by rw [lt_inv_comm₀ one_pos h0]; simpa using h1
  have : Real.exp (-h⁻¹) < Real.exp (-1) := Real.exp_lt_exp.2 (by linarith)
  have he : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have := Real.exp_one_gt_d9
  nlinarith

/-- Lower bound on the curved side, for every admissible path. -/
theorem curved_ge {h : ℝ} (h0 : 0 < h) :
    edist (F 0) (F (h / 2)) + edist (F (h / 2)) (F h) ≤ subDist 𝓘(ℝ, P) 𝓘(ℝ, ℝ) F 0 h := by
  unfold subDist
  refine le_iInf fun γ => le_iInf fun hγ0 => le_iInf fun hγ1 => le_iInf fun hs => ?_
  have hcont : ContinuousOn γ (Icc 0 1) := hs.continuousOn
  have hm : h / 2 ∈ Icc (γ 0) (γ 1) := by rw [hγ0, hγ1]; constructor <;> linarith
  obtain ⟨t0, ht0, hγt0⟩ := intermediate_value_Icc zero_le_one hcont hm
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, P) 1 (F ∘ γ) (Icc 0 1) :=
    (F_smooth.of_le (by simp)).comp_contMDiffOn hs
  rw [← pathELength_add ht0.1 ht0.2]
  gcongr
  · rw [← rdist]
    exact riemannianEDist_le_pathELength (hsm.mono (Icc_subset_Icc le_rfl ht0.2))
      (by simp [hγ0]) (by simp [hγt0]) ht0.1
  · rw [← rdist]
    exact riemannianEDist_le_pathELength (hsm.mono (Icc_subset_Icc ht0.1 le_rfl))
      (by simp [hγt0]) (by simp [hγ1]) ht0.2

end OMA.P235293

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235293.main) := by
  open OMA.P235293 OMA.S_mo_235293 Manifold Bundle Set Filter Topology in
  intro H
  obtain ⟨U, hU, hprop⟩ := H P P 𝓘(ℝ, P) P ℝ ℝ 𝓘(ℝ, ℝ) ℝ F F_smooth F_emb F_imm 0
  have hc : Tendsto (fun h : ℝ => -‖F h‖) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun h : ℝ => -‖F h‖) := F_contDiff.continuous.norm.neg
    simpa [F_zero] using this.tendsto 0
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), (0 < h ∧ h < 1) ∧ h ∈ U ∧ -‖F h‖ ∈ U := by
    have h01 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
    refine h01.and ?_
    have hU' : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ U := nhdsWithin_le_nhds hU
    have hU'' : ∀ᶠ h in 𝓝[>] (0 : ℝ), -‖F h‖ ∈ U := nhdsWithin_le_nhds (hc hU)
    exact hU'.and hU''
  obtain ⟨h, ⟨h0, h1⟩, hhU, hcU⟩ := hev.exists
  have hcn : -‖F h‖ ≤ 0 := by simp
  have hFc : ‖F (-‖F h‖)‖ = ‖F h‖ := by rw [F_neg hcn, norm_smul, norm_e0]; simp
  have hle : riemannianEDist 𝓘(ℝ, P) (F 0) (F h) ≤ riemannianEDist 𝓘(ℝ, P) (F 0) (F (-‖F h‖)) := by
    rw [rdist, rdist, F_zero, edist_zero_left, edist_zero_left, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe]
    simp [hFc]
  have key := hprop h hhU _ hcU hle
  have up := sub_le_flat hcn
  have lo := curved_ge h0
  have st := strict_tri h0 h1
  have hlt : edist (F 0) (F (-‖F h‖)) < edist (F 0) (F (h / 2)) + edist (F (h / 2)) (F h) := by
    rw [F_zero, edist_zero_left, edist_zero_left, edist_nndist]
    rw [← ENNReal.coe_add, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    simpa [hFc, dist_eq_norm, norm_sub_rev] using st
  exact absurd (key.trans up) (not_le.2 (hlt.trans_le lo))
