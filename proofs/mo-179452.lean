import OMAStatements.S_mo_179452
import Mathlib

namespace OMA.P179452

open Filter Topology Metric Set Complex
open scoped ContDiff

/-- The counterexample: f(z) = z + (1/4 - |z|^2) z + (i/10) z. -/
noncomputable def F (z : ℂ) : ℂ := z + ((1 / 4 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ)) * z + (I / 10) * z

theorem F_smooth : ContDiff ℝ ω F := by
  unfold F
  have h1 : ContDiff ℝ ω (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ)
  exact (contDiff_id.add ((contDiff_const.sub h1).mul contDiff_id)).add
    (contDiff_const.mul contDiff_id)

theorem F_eq (z : ℂ) : F z = z * (((5 / 4 - ‖z‖ ^ 2 : ℝ) : ℂ) + I / 10) := by
  unfold F; push_cast; ring

theorem normSq_F (z : ℂ) :
    normSq (F z) = normSq z * ((5 / 4 - normSq z) ^ 2 + 1 / 100) := by
  rw [F_eq, normSq_mul, ← Complex.normSq_eq_norm_sq]
  congr 1
  rw [normSq_apply]
  simp
  ring

theorem F_maps : MapsTo F (closedBall 0 1) (closedBall 0 1) := by
  intro z hz
  simp only [mem_closedBall, dist_zero_right] at hz ⊢
  have hs0 : 0 ≤ normSq z := normSq_nonneg z
  have hs1 : normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have h : ‖F z‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_F]
    nlinarith [mul_nonneg (mul_nonneg hs0 hs0) (sub_nonneg.2 hs1), sq_nonneg (normSq z - 1 / 2)]
  nlinarith [norm_nonneg (F z)]

/-- u(t) = 4 - 3 e^(-t/2). -/
noncomputable def u (t : ℝ) : ℝ := 4 - 3 * Real.exp (-t / 2)

/-- r(t) = u(t)^(-1/2). -/
noncomputable def r (t : ℝ) : ℝ := (Real.sqrt (u t))⁻¹

/-- The explicit solution from p = 1. -/
noncomputable def X (t : ℝ) : ℂ := (r t : ℂ) * cexp (((t / 10 : ℝ) : ℂ) * I)

theorem u_ge (t : ℝ) (ht : 0 ≤ t) : 1 ≤ u t := by
  unfold u
  have : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

theorem u_le (t : ℝ) : u t ≤ 4 := by
  unfold u; linarith [Real.exp_pos (-t / 2)]

theorem r_pos (t : ℝ) (ht : 0 ≤ t) : 0 < r t := by
  unfold r; have := u_ge t ht; positivity

theorem r_le (t : ℝ) (ht : 0 ≤ t) : r t ≤ 1 := by
  unfold r
  have h1 : 1 ≤ Real.sqrt (u t) := by rw [Real.one_le_sqrt]; exact u_ge t ht
  exact inv_le_one_of_one_le₀ h1

theorem r_ge (t : ℝ) (ht : 0 ≤ t) : 1 / 2 ≤ r t := by
  unfold r
  have h1 : Real.sqrt (u t) ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (u_le t)
  have h0 : 0 < Real.sqrt (u t) := Real.sqrt_pos.2 (by linarith [u_ge t ht])
  rw [one_div]
  exact inv_anti₀ h0 h1

theorem r_deriv (t : ℝ) (ht : 0 ≤ t) : HasDerivAt r (r t * (1 / 4 - r t ^ 2)) t := by
  have hu : HasDerivAt u (3 / 2 * Real.exp (-t / 2)) t := by
    have h2 := (hasDerivAt_const t (4 : ℝ)).sub
      ((((hasDerivAt_neg t).div_const 2).exp).const_mul 3)
    show HasDerivAt (fun s => 4 - 3 * Real.exp (-s / 2)) _ t
    exact h2.congr_deriv (by ring)
  have hu1 := u_ge t ht
  have hsq := hu.sqrt (by linarith)
  have hinv := hsq.inv (Real.sqrt_pos.2 (by linarith)).ne'
  show HasDerivAt (fun y => (Real.sqrt (u y))⁻¹) _ t
  refine hinv.congr_deriv ?_
  have hs0 : 0 < Real.sqrt (u t) := Real.sqrt_pos.2 (by linarith)
  have hss : Real.sqrt (u t) ^ 2 = u t := Real.sq_sqrt (by linarith)
  have he : 3 * Real.exp (-t / 2) = 4 - u t := by unfold u; ring
  unfold r
  field_simp
  rw [hss]
  have he2 : Real.exp (-(t / 2)) = Real.exp (-t / 2) := by rw [neg_div]
  rw [he2]
  nlinarith [he]

theorem X_norm (t : ℝ) (ht : 0 ≤ t) : ‖X t‖ = r t := by
  unfold X
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (r_pos t ht)]

theorem X_deriv (t : ℝ) (ht : 0 ≤ t) : HasDerivAt X (F (X t) - X t) t := by
  have h1 := (r_deriv t ht).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => cexp (((s / 10 : ℝ) : ℂ) * I))
      (cexp (((t / 10 : ℝ) : ℂ) * I) * ((1 / 10 : ℂ) * I)) t := by
    have h3 := (((hasDerivAt_id t).div_const 10).ofReal_comp).mul_const I
    refine h3.cexp.congr_deriv ?_
    simp
  refine (h1.mul h2).congr_deriv ?_
  rw [F_eq, X_norm t ht]
  unfold X
  push_cast
  ring

theorem X_zero : X 0 = 1 := by
  simp [X, r, u]
  norm_num

theorem X_re (t : ℝ) (_ht : 0 ≤ t) : (X t).re = r t * Real.cos (t / 10) := by
  unfold X
  rw [re_ofReal_mul, exp_ofReal_mul_I_re]

theorem lip : ∃ K, LipschitzOnWith K (fun z => F z - z) (closedBall (0 : ℂ) 1) := by
  have hc : ContDiff ℝ 1 (fun z => F z - z) :=
    (F_smooth.sub contDiff_id).of_le (by exact_mod_cast le_top)
  exact hc.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 1)

end OMA.P179452

open OMA.P179452 Filter Topology Metric Set Complex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179452.main) := by
  intro h
  obtain ⟨x, hx0, hxc, hxd, hxB, q, -, hlim⟩ := h F F_smooth F_maps 1 (by simp)
  obtain ⟨K, hK⟩ := lip
  -- right derivative of x at 0
  have hx0d : HasDerivWithinAt x (F (x 0) - x 0) (Ici 0) 0 := by
    have hdiff : DifferentiableOn ℝ x (Ioi 0) := fun t ht =>
      (hxd t ht).differentiableAt.differentiableWithinAt
    have hcw : ContinuousWithinAt x (Ioi 0) 0 :=
      (hxc 0 (Set.mem_Ici.2 le_rfl)).mono Ioi_subset_Ici_self
    apply hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hcw self_mem_nhdsWithin
    have hV : Continuous (fun z => F z - z) := (F_smooth.sub contDiff_id).continuous
    have hl : Tendsto (fun t => F (x t) - x t) (𝓝[>] 0) (𝓝 (F (x 0) - x 0)) :=
      (hV.tendsto (x 0)).comp hcw
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hxd t ht).deriv.symm
  have heq : ∀ t, 0 ≤ t → x t = X t := by
    intro t ht
    have := ODE_solution_unique_of_mem_Icc_right (v := fun _ z => F z - z)
      (s := fun _ => closedBall (0 : ℂ) 1) (K := K) (a := 0) (b := t + 1)
      (fun _ _ => hK) (hxc.mono Icc_subset_Ici_self)
      (fun s hs => by
        rcases eq_or_lt_of_le hs.1 with h0 | h0
        · subst h0; exact hx0d
        · exact (hxd s h0).hasDerivWithinAt)
      (fun s hs => hxB s hs.1)
      (fun s hs => (X_deriv s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (X_deriv s hs.1).hasDerivWithinAt)
      (fun s hs => by
        simp only [mem_closedBall, dist_zero_right]
        rw [X_norm s hs.1]; exact r_le s hs.1)
      (by rw [hx0, X_zero])
    exact this ⟨ht, by linarith⟩
  have hX : Tendsto X atTop (𝓝 q) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact heq t ht
  have hre : Tendsto (fun t => (X t).re) atTop (𝓝 q.re) :=
    (continuous_re.tendsto q).comp hX
  have ha : Tendsto (fun k : ℕ => (k : ℝ) * (20 * Real.pi)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hb : Tendsto (fun k : ℕ => (k : ℝ) * (20 * Real.pi) + 10 * Real.pi) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ha
  have h1 : 1 / 2 ≤ q.re := by
    refine ge_of_tendsto (hre.comp ha) (Eventually.of_forall fun k => ?_)
    have hk : (0 : ℝ) ≤ (k : ℝ) * (20 * Real.pi) := by positivity
    simp only [Function.comp]
    rw [X_re _ hk, show (k : ℝ) * (20 * Real.pi) / 10 = (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_nat_mul_two_pi, mul_one]
    exact r_ge _ hk
  have h2 : q.re ≤ -(1 / 2) := by
    refine le_of_tendsto (hre.comp hb) (Eventually.of_forall fun k => ?_)
    have hk : (0 : ℝ) ≤ (k : ℝ) * (20 * Real.pi) + 10 * Real.pi := by positivity
    simp only [Function.comp]
    rw [X_re _ hk, show ((k : ℝ) * (20 * Real.pi) + 10 * Real.pi) / 10
        = (k : ℝ) * (2 * Real.pi) + Real.pi by ring,
      Real.cos_add_pi, Real.cos_nat_mul_two_pi]
    have := r_ge _ hk
    linarith
  linarith
