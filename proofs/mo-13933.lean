import OMAStatements.S_mo_13933

-- Problem: Dropping three bodies
-- Upstream: formal-conjectures statements/mo-13933.lean:0 (declaration OMA.S_mo_13933.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped BigOperators ContDiff RealInnerProductSpace

namespace OMA.S_mo_13933.Proof

-- ============================================================================
-- Section 1: Elementary Real Analysis Helpers
-- ============================================================================

lemma hasDerivAt_congr_deriv {f : ℝ → ℝ} {d₁ d₂ t : ℝ} (h : HasDerivAt f d₁ t) (heq : d₁ = d₂) :
    HasDerivAt f d₂ t := heq ▸ h

lemma eq_const_of_deriv_eq_zero_Ico {b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ico 0 b))
    (hderiv : ∀ t ∈ Set.Ioo 0 b, HasDerivAt f 0 t) :
    ∀ t ∈ Set.Ico 0 b, f t = f 0 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · rfl
  · have hsub_cc : Set.Icc 0 t ⊆ Set.Ico 0 b :=
      fun x hx => ⟨hx.1, hx.2.trans_lt ht.2⟩
    have hsub_oo : interior (Set.Icc 0 t) ⊆ Set.Ioo 0 b := by
      rw [interior_Icc]
      exact fun x hx => ⟨hx.1, hx.2.trans ht.2⟩
    have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 t)) :=
      fun x hx => (hderiv x (hsub_oo hx)).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn f (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (hcont.mono hsub_cc) hdiff
        (fun x hx => by rw [(hderiv x (hsub_oo hx)).deriv])
    have hanti : AntitoneOn f (Set.Icc 0 t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (hcont.mono hsub_cc) hdiff
        (fun x hx => by rw [(hderiv x (hsub_oo hx)).deriv])
    exact le_antisymm
      (hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1)
      (hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1)

lemma gronwall_zero_Icc {T K : ℝ} (hT : 0 < T) {g dg : ℝ → ℝ}
    (hcont : ContinuousOn g (Set.Icc 0 T))
    (hg0 : g 0 = 0)
    (hgnn : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t)
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt g (dg t) t)
    (hbound : ∀ t ∈ Set.Ioo 0 T, dg t ≤ K * g t) :
    ∀ t ∈ Set.Icc 0 T, g t = 0 := by
  let f : ℝ → ℝ := fun t => Real.exp (-K * t) * g t
  have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont
  have hf_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt f (Real.exp (-K * t) * (dg t - K * g t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun x => Real.exp (-K * x)) (Real.exp (-K * t) * (-K)) t := by
      have hlin : HasDerivAt (fun x => -K * x) (-K) t := by
        simpa using (hasDerivAt_id t).const_mul (-K)
      simpa using hlin.exp
    have h2 := h1.fun_mul (hderiv t ht)
    exact hasDerivAt_congr_deriv h2 (by ring)
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Icc 0 T)) := by
    rw [interior_Icc]
    exact fun t ht => (hf_deriv t ht).differentiableAt.differentiableWithinAt
  have hf_anti : AntitoneOn f (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hf_cont hf_diff ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hf_deriv t ht).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hbound t ht))
  intro t ht
  have hle : f t ≤ f 0 := hf_anti ⟨le_rfl, hT.le⟩ ht ht.1
  have hf0 : f 0 = 0 := by simp [f, hg0]
  rw [hf0] at hle
  have hge : 0 ≤ f t := mul_nonneg (Real.exp_pos _).le (hgnn t ht)
  have hfeq : f t = 0 := le_antisymm hle hge
  exact (mul_eq_zero.mp hfeq).resolve_left (Real.exp_pos _).ne'

lemma exists_first_nonpos {a b : ℝ} {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Ico a b))
    (hpos : 0 < φ a)
    (hneg : ∃ t ∈ Set.Ico a b, φ t ≤ 0) :
    ∃ t₁ ∈ Set.Ioo a b, φ t₁ = 0 ∧ ∀ t ∈ Set.Ico a t₁, 0 < φ t := by
  let S : Set ℝ := {t ∈ Set.Ico a b | φ t ≤ 0}
  have hSne : S.Nonempty := hneg
  have hSbdd : BddBelow S := ⟨a, fun x hx => hx.1.1⟩
  let t₁ := sInf S
  have ha_le : a ≤ t₁ := le_csInf hSne (fun x hx => hx.1.1)
  obtain ⟨t₀, ht₀S⟩ := hneg
  have ht₁_le_t₀ : t₁ ≤ t₀ := csInf_le hSbdd ht₀S
  have ht₁_lt_b : t₁ < b := ht₁_le_t₀.trans_lt ht₀S.1.2
  have ht₁_mem : t₁ ∈ Set.Ico a b := ⟨ha_le, ht₁_lt_b⟩
  have hφ_le : φ t₁ ≤ 0 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont t₁ ht₁_mem) (φ t₁) hgt
    obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right t₁ hδ_pos)
    have hle_x : t₁ ≤ x := csInf_le hSbdd hxS
    have hdist : dist x t₁ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_x)]
      linarith
    have hφx := hδ hxS.1 hdist
    rw [Real.dist_eq, abs_lt] at hφx
    linarith [hxS.2]
  have ha_lt : a < t₁ := lt_of_le_of_ne ha_le (fun heq => by rw [← heq] at hφ_le; linarith)
  have hpos_before : ∀ t ∈ Set.Ico a t₁, 0 < φ t := by
    intro t ht
    by_contra hle
    push Not at hle
    have htS : t ∈ S := ⟨⟨ht.1, ht.2.trans ht₁_lt_b⟩, hle⟩
    exact not_le_of_gt ht.2 (csInf_le hSbdd htS)
  have hφ_ge : 0 ≤ φ t₁ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont t₁ ht₁_mem) (-φ t₁) (neg_pos.mpr hlt)
    let x := t₁ - min (δ / 2) ((t₁ - a) / 2)
    have hmin_pos : 0 < min (δ / 2) ((t₁ - a) / 2) := lt_min (by linarith) (by linarith)
    have hx_ge : a ≤ x := by
      have : min (δ / 2) ((t₁ - a) / 2) ≤ (t₁ - a) / 2 := min_le_right _ _
      linarith
    have hx_lt : x < t₁ := by linarith
    have hdist : dist x t₁ < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : min (δ / 2) ((t₁ - a) / 2) ≤ δ / 2 := min_le_left _ _
      linarith
    have hφx := hδ ⟨hx_ge, hx_lt.trans ht₁_lt_b⟩ hdist
    rw [Real.dist_eq, abs_lt] at hφx
    linarith [hpos_before x ⟨hx_ge, hx_lt⟩]
  exact ⟨t₁, ⟨ha_lt, ht₁_lt_b⟩, le_antisymm hφ_le hφ_ge, hpos_before⟩

lemma deriv_nonneg_of_neg_left {a t₁ d : ℝ} (hat : a < t₁) {h : ℝ → ℝ}
    (hderiv : HasDerivAt h d t₁) (h0 : h t₁ = 0)
    (hneg : ∀ t ∈ Set.Ioo a t₁, h t < 0) : 0 ≤ d := by
  by_contra hlt
  push Not at hlt
  have htend := hderiv.tendsto_slope_zero_left
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (-d) (neg_pos.mpr hlt)
  let s := -min (δ / 2) ((t₁ - a) / 2)
  have hs_neg : s < 0 := by
    have : 0 < min (δ / 2) ((t₁ - a) / 2) := lt_min (by linarith) (by linarith)
    linarith
  have hs_dist : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_neg hs_neg]
    have : min (δ / 2) ((t₁ - a) / 2) ≤ δ / 2 := min_le_left _ _
    linarith
  have hsl := hδ hs_neg hs_dist
  rw [Real.dist_eq, abs_lt] at hsl
  have hts_mem : t₁ + s ∈ Set.Ioo a t₁ := by
    constructor
    · have : min (δ / 2) ((t₁ - a) / 2) ≤ (t₁ - a) / 2 := min_le_right _ _
      linarith
    · linarith
  have hhts : h (t₁ + s) < 0 := hneg (t₁ + s) hts_mem
  have hslope_pos : 0 < s⁻¹ • (h (t₁ + s) - h t₁) := by
    rw [smul_eq_mul, h0, sub_zero]
    exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr hs_neg) hhts
  linarith

lemma tendsto_div_zero_Ioo {tc : ℝ} (htc : 0 < tc) {p dp : ℝ → ℝ}
    (hcont : ContinuousOn p (Set.Ico 0 tc)) (hp0 : p 0 = 0)
    (hderiv : ∀ t ∈ Set.Ioo 0 tc, HasDerivAt p (dp t) t)
    (hdp : ContinuousWithinAt dp (Set.Ico 0 tc) 0) :
    ∀ ε > 0, ∃ δ ∈ Set.Ioo 0 tc, ∀ t ∈ Set.Ioo 0 δ, |p t / t - dp 0| < ε := by
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousWithinAt_iff.mp hdp ε hε
  let δ := min (δ₀ / 2) (tc / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_lt : δ < tc := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, ?_⟩
  intro t ht
  have htc_t : t < tc := ht.2.trans hδ_lt
  have hsub_cc : Set.Icc 0 t ⊆ Set.Ico 0 tc := fun x hx => ⟨hx.1, hx.2.trans_lt htc_t⟩
  have hsub_oo : Set.Ioo 0 t ⊆ Set.Ioo 0 tc := fun x hx => ⟨hx.1, hx.2.trans htc_t⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope p dp ht.1 (hcont.mono hsub_cc)
    (fun x hx => hderiv x (hsub_oo hx))
  rw [hp0, sub_zero, sub_zero] at hslope
  rw [← hslope]
  have hc_dist : dist c 0 < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    have : δ ≤ δ₀ / 2 := min_le_left _ _
    linarith [hc.2, ht.2]
  simpa [Real.dist_eq] using hδ₀ ⟨hc.1.le, hc.2.trans htc_t⟩ hc_dist

lemma pos_on_Ico_of_ne_zero {b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ico 0 b))
    (h0 : 0 < f 0) (hne : ∀ t ∈ Set.Ico 0 b, f t ≠ 0) :
    ∀ t ∈ Set.Ico 0 b, 0 < f t := by
  intro t ht
  by_contra hle
  push Not at hle
  have hlt : f t < 0 := lt_of_le_of_ne hle (hne t ht)
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 b := fun x hx => ⟨hx.1, hx.2.trans_lt ht.2⟩
  have hmem : (0 : ℝ) ∈ Set.Icc (f t) (f 0) := ⟨hlt.le, h0.le⟩
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' ht.1 (hcont.mono hsub) hmem
  exact hne c (hsub hc) hfc

lemma negdef_near_zero {tc : ℝ} (htc : 0 < tc)
    {p11 p12 p22 dp11 dp12 dp22 : ℝ → ℝ}
    (hp11_c : ContinuousOn p11 (Set.Ico 0 tc))
    (hp12_c : ContinuousOn p12 (Set.Ico 0 tc))
    (hp22_c : ContinuousOn p22 (Set.Ico 0 tc))
    (hp11_0 : p11 0 = 0) (hp12_0 : p12 0 = 0) (hp22_0 : p22 0 = 0)
    (hp11_d : ∀ t ∈ Set.Ioo 0 tc, HasDerivAt p11 (dp11 t) t)
    (hp12_d : ∀ t ∈ Set.Ioo 0 tc, HasDerivAt p12 (dp12 t) t)
    (hp22_d : ∀ t ∈ Set.Ioo 0 tc, HasDerivAt p22 (dp22 t) t)
    (hdp11_c : ContinuousWithinAt dp11 (Set.Ico 0 tc) 0)
    (hdp12_c : ContinuousWithinAt dp12 (Set.Ico 0 tc) 0)
    (hdp22_c : ContinuousWithinAt dp22 (Set.Ico 0 tc) 0)
    (htr0 : dp11 0 + dp22 0 < 0)
    (hdet0 : 0 < dp11 0 * dp22 0 - dp12 0 ^ 2) :
    ∃ δ ∈ Set.Ioo 0 tc, ∀ t ∈ Set.Ioo 0 δ,
      p11 t + p22 t < 0 ∧ 0 < p11 t * p22 t - p12 t ^ 2 := by
  let a0 := dp11 0
  let b0 := dp12 0
  let c0 := dp22 0
  let A := -(a0 + c0)
  let B := a0 * c0 - b0 ^ 2
  let K := |a0| + |b0| + |c0| + 1
  have hA : 0 < A := by dsimp [A, a0, c0]; linarith
  have hB : 0 < B := hdet0
  have hK : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg a0, abs_nonneg b0, abs_nonneg c0]
  let ε := min (A / 4) (min (B / (8 * K)) 1)
  have hε : 0 < ε := lt_min (by linarith) (lt_min (div_pos hB (by linarith)) zero_lt_one)
  obtain ⟨δ1, hδ1_mem, hδ1⟩ := tendsto_div_zero_Ioo htc hp11_c hp11_0 hp11_d hdp11_c ε hε
  obtain ⟨δ2, hδ2_mem, hδ2⟩ := tendsto_div_zero_Ioo htc hp12_c hp12_0 hp12_d hdp12_c ε hε
  obtain ⟨δ3, hδ3_mem, hδ3⟩ := tendsto_div_zero_Ioo htc hp22_c hp22_0 hp22_d hdp22_c ε hε
  let δ := min δ1 (min δ2 δ3)
  have hδ_pos : 0 < δ := lt_min hδ1_mem.1 (lt_min hδ2_mem.1 hδ3_mem.1)
  have hδ_lt : δ < tc := lt_of_le_of_lt (min_le_left _ _) hδ1_mem.2
  refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, fun t ht => ?_⟩
  have hda : |p11 t / t - a0| < ε := hδ1 t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have hdb : |p12 t / t - b0| < ε :=
    hδ2 t ⟨ht.1, lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hdc : |p22 t / t - c0| < ε :=
    hδ3 t ⟨ht.1, lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hεA : ε ≤ A / 4 := min_le_left _ _
  have hεB : ε ≤ B / (8 * K) := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hεK : 8 * ε * K ≤ B := by
    have := (le_div_iff₀ (by linarith : 0 < 8 * K)).mp hεB
    linarith
  have ha := abs_lt.mp hda
  have hc := abs_lt.mp hdc
  have htr_div : p11 t / t + p22 t / t < 0 := by linarith
  have htr : p11 t + p22 t < 0 := by
    have hdiv : (p11 t + p22 t) / t < 0 := by rwa [add_div]
    have hmul := mul_lt_mul_of_pos_right hdiv ht.1
    rwa [div_mul_cancel₀ _ ht.1.ne', zero_mul] at hmul
  have hdet_div : 0 < (p11 t / t) * (p22 t / t) - (p12 t / t) ^ 2 := by
    have h1 : |(p11 t / t - a0) * c0| ≤ ε * |c0| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hda.le (abs_nonneg _)
    have h2 : |a0 * (p22 t / t - c0)| ≤ |a0| * ε := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdc.le (abs_nonneg _)
    have h3 : |(p11 t / t - a0) * (p22 t / t - c0)| ≤ ε * 1 := by
      rw [abs_mul]; exact mul_le_mul hda.le (hdc.le.trans hε1) (abs_nonneg _) hε.le
    have h4 : |2 * b0 * (p12 t / t - b0)| ≤ 2 * |b0| * ε := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left hdb.le (by positivity)
    have h5 : |(p12 t / t - b0) ^ 2| ≤ ε * 1 := by
      rw [abs_pow, sq]; exact mul_le_mul hdb.le (hdb.le.trans hε1) (abs_nonneg _) hε.le
    rw [abs_le] at h1 h2 h3 h4 h5
    have hexp : (p11 t / t) * (p22 t / t) - (p12 t / t) ^ 2 =
        B + (p11 t / t - a0) * c0 + a0 * (p22 t / t - c0) +
        (p11 t / t - a0) * (p22 t / t - c0) -
        2 * b0 * (p12 t / t - b0) - (p12 t / t - b0) ^ 2 := by
      dsimp [B]; ring
    rw [hexp]
    have hsumK : ε * |c0| + |a0| * ε + ε * 1 + 2 * |b0| * ε + ε * 1 ≤ 2 * ε * K := by
      dsimp [K]
      nlinarith [abs_nonneg a0, abs_nonneg b0, abs_nonneg c0]
    linarith
  have hdet : 0 < p11 t * p22 t - p12 t ^ 2 := by
    have hdiv : 0 < (p11 t * p22 t - p12 t ^ 2) / t ^ 2 := by
      have heq : (p11 t * p22 t - p12 t ^ 2) / t ^ 2 = (p11 t / t) * (p22 t / t) - (p12 t / t) ^ 2 := by ring
      rwa [heq]
    have hmul := mul_lt_mul_of_pos_right hdiv (sq_pos_of_pos ht.1)
    rwa [div_mul_cancel₀ _ (sq_pos_of_pos ht.1).ne', zero_mul] at hmul
  exact ⟨htr, hdet⟩

lemma negdef_bootstrap {tc : ℝ}
    {p11 p12 p22 dp11 dp12 dp22 : ℝ → ℝ}
    (hp11_c : ContinuousOn p11 (Set.Ico 0 tc))
    (hp12_c : ContinuousOn p12 (Set.Ico 0 tc))
    (hp22_c : ContinuousOn p22 (Set.Ico 0 tc))
    (hp11_d : ∀ t ∈ Set.Ioo 0 tc, HasDerivAt p11 (dp11 t) t)
    (hp12_d : ∀ t ∈ Set.Ioo 0 tc, HasDerivAt p12 (dp12 t) t)
    (hp22_d : ∀ t ∈ Set.Ioo 0 tc, HasDerivAt p22 (dp22 t) t)
    (hnear0 : ∃ δ ∈ Set.Ioo 0 tc, ∀ t ∈ Set.Ioo 0 δ,
      p11 t + p22 t < 0 ∧ 0 < p11 t * p22 t - p12 t ^ 2)
    (hker_neg : ∀ t ∈ Set.Ioo 0 tc, ∀ w₁ w₂ : ℝ, (w₁ ≠ 0 ∨ w₂ ≠ 0) →
      p11 t * w₁ + p12 t * w₂ = 0 → p12 t * w₁ + p22 t * w₂ = 0 →
      w₁ ^ 2 * dp11 t + 2 * w₁ * w₂ * dp12 t + w₂ ^ 2 * dp22 t < 0) :
    ∀ t ∈ Set.Ioo 0 tc, p11 t + p22 t < 0 ∧ 0 < p11 t * p22 t - p12 t ^ 2 := by
  obtain ⟨δ, hδ_mem, hδ_nd⟩ := hnear0
  let φ : ℝ → ℝ := fun t => min (-(p11 t + p22 t)) (p11 t * p22 t - p12 t ^ 2)
  by_contra hnot
  push Not at hnot
  obtain ⟨t₀, ht₀_mem, ht₀_fail⟩ := hnot
  have hφ_t₀ : φ t₀ ≤ 0 := by
    dsimp [φ]
    by_cases htr : p11 t₀ + p22 t₀ < 0
    · exact (min_le_right _ _).trans (ht₀_fail htr)
    · push Not at htr
      exact (min_le_left _ _).trans (by linarith)
  have ht₀_ge : δ / 2 ≤ t₀ := by
    by_contra hlt
    push Not at hlt
    have hnd := hδ_nd t₀ ⟨ht₀_mem.1, by linarith [hδ_mem.1]⟩
    have hpos : 0 < φ t₀ := lt_min (by linarith [hnd.1]) hnd.2
    linarith
  have hφ_cont : ContinuousOn φ (Set.Ico (δ / 2) tc) := by
    have hsub : Set.Ico (δ / 2) tc ⊆ Set.Ico 0 tc := fun s hs => ⟨by linarith [hs.1, hδ_mem.1], hs.2⟩
    exact (((hp11_c.mono hsub).add (hp22_c.mono hsub)).neg).inf
      (((hp11_c.mono hsub).mul (hp22_c.mono hsub)).sub ((hp12_c.mono hsub).pow 2))
  have hφ_start : 0 < φ (δ / 2) := by
    have hnd := hδ_nd (δ / 2) ⟨by linarith [hδ_mem.1], by linarith [hδ_mem.1]⟩
    exact lt_min (by linarith [hnd.1]) hnd.2
  obtain ⟨t₁, ht₁_mem, hφ_t₁, hφ_before⟩ :=
    exists_first_nonpos hφ_cont hφ_start ⟨t₀, ⟨ht₀_ge, ht₀_mem.2⟩, hφ_t₀⟩
  have ht₁_oo : t₁ ∈ Set.Ioo 0 tc := ⟨by linarith [ht₁_mem.1, hδ_mem.1], ht₁_mem.2⟩
  have hnd_before : ∀ t ∈ Set.Ioo 0 t₁, p11 t + p22 t < 0 ∧ 0 < p11 t * p22 t - p12 t ^ 2 := by
    intro t ht
    by_cases hlt : t < δ / 2
    · exact hδ_nd t ⟨ht.1, by linarith [hδ_mem.1]⟩
    · push Not at hlt
      have hpos := hφ_before t ⟨hlt, ht.2⟩
      dsimp [φ] at hpos
      exact ⟨by linarith [(lt_min_iff.mp hpos).1], (lt_min_iff.mp hpos).2⟩
  have hdet_zero : p11 t₁ * p22 t₁ - p12 t₁ ^ 2 = 0 := by
    have hdet_ge : 0 ≤ p11 t₁ * p22 t₁ - p12 t₁ ^ 2 := by
      linarith [min_le_right (-(p11 t₁ + p22 t₁)) (p11 t₁ * p22 t₁ - p12 t₁ ^ 2)]
    rcases min_choice (-(p11 t₁ + p22 t₁)) (p11 t₁ * p22 t₁ - p12 t₁ ^ 2) with hmin | hmin
    · have htr0 : p11 t₁ + p22 t₁ = 0 := by linarith
      have hrew : p11 t₁ * p22 t₁ - p12 t₁ ^ 2 = -(p11 t₁ ^ 2 + p12 t₁ ^ 2) := by
        have hp22 : p22 t₁ = -p11 t₁ := by linarith
        rw [hp22]; ring
      linarith [sq_nonneg (p11 t₁), sq_nonneg (p12 t₁)]
    · linarith
  have hker : ∃ w₁ w₂ : ℝ, (w₁ ≠ 0 ∨ w₂ ≠ 0) ∧
      p11 t₁ * w₁ + p12 t₁ * w₂ = 0 ∧ p12 t₁ * w₁ + p22 t₁ * w₂ = 0 := by
    by_cases h11 : p11 t₁ = 0
    · have h12 : p12 t₁ = 0 := by
        rw [h11, zero_mul, zero_sub, neg_eq_zero, sq_eq_zero_iff] at hdet_zero
        exact hdet_zero
      exact ⟨1, 0, Or.inl one_ne_zero, by simp [h11, h12], by simp [h12]⟩
    · refine ⟨-p12 t₁, p11 t₁, Or.inr h11, by ring, ?_⟩
      nlinarith
  obtain ⟨w₁, w₂, hw_ne, hker1, hker2⟩ := hker
  let h : ℝ → ℝ := fun t => w₁ ^ 2 * p11 t + 2 * w₁ * w₂ * p12 t + w₂ ^ 2 * p22 t
  have hh_t₁ : h t₁ = 0 := by
    dsimp [h]
    linear_combination w₁ * hker1 + w₂ * hker2
  have hh_neg : ∀ t ∈ Set.Ioo 0 t₁, h t < 0 := by
    intro t ht
    obtain ⟨htr, hdet⟩ := hnd_before t ht
    have hp11_neg : p11 t < 0 := by
      by_contra hge; push Not at hge
      have hp22_neg : p22 t < 0 := by linarith
      nlinarith [sq_nonneg (p12 t)]
    have hmul : p11 t * h t =
        (p11 t * w₁ + p12 t * w₂) ^ 2 + (p11 t * p22 t - p12 t ^ 2) * w₂ ^ 2 := by
      dsimp [h]; ring
    have hpos : 0 < p11 t * h t := by
      rw [hmul]
      by_cases hw2 : w₂ = 0
      · have hw1 : w₁ ≠ 0 := hw_ne.resolve_right (not_not.mpr hw2)
        have : p11 t * w₁ + p12 t * w₂ ≠ 0 := by
          rw [hw2, mul_zero, add_zero]; exact mul_ne_zero hp11_neg.ne hw1
        nlinarith [sq_pos_of_ne_zero this]
      · nlinarith [sq_nonneg (p11 t * w₁ + p12 t * w₂), sq_pos_of_ne_zero hw2]
    nlinarith
  have hh_deriv : HasDerivAt h
      (w₁ ^ 2 * dp11 t₁ + 2 * w₁ * w₂ * dp12 t₁ + w₂ ^ 2 * dp22 t₁) t₁ := by
    have h1 := (hp11_d t₁ ht₁_oo).const_mul (w₁ ^ 2)
    have h2 := (hp12_d t₁ ht₁_oo).const_mul (2 * w₁ * w₂)
    have h3 := (hp22_d t₁ ht₁_oo).const_mul (w₂ ^ 2)
    exact (h1.fun_add h2).fun_add h3
  have hd_nonneg := deriv_nonneg_of_neg_left ht₁_oo.1 hh_deriv hh_t₁ hh_neg
  have hd_neg := hker_neg t₁ ht₁_oo w₁ w₂ hw_ne hker1 hker2
  linarith

-- ============================================================================
-- Section 2: Velocity, Projected Coordinates, Center of Mass, and Planarity
-- ============================================================================

noncomputable def vel (q : Positions) (tc : ℝ) (i : Fin 3) (t : ℝ) : Space :=
  derivWithin (q i) (Set.Ico 0 tc) t

lemma vel_continuousOn {m : Fin 3 → ℝ} {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) (i : Fin 3) :
    ContinuousOn (vel q tc i) (Set.Ico 0 tc) := by
  have hc2 : ContDiffOn ℝ (1 + 1) (q i) (Set.Ico 0 tc) := (hq.2.1 i).2.1
  have h1 := (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 tc)).mp hc2
  exact h1.2.2.continuousOn

lemma vel_zero {m : Fin 3 → ℝ} {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) (i : Fin 3) :
    vel q tc i 0 = 0 :=
  (hq.2.1 i).2.2

lemma pos_hasDerivAt {m : Fin 3 → ℝ} {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) (i : Fin 3) {t : ℝ} (ht : t ∈ Set.Ioo 0 tc) :
    HasDerivAt (q i) (vel q tc i t) t := by
  have hc2 : ContDiffOn ℝ (1 + 1) (q i) (Set.Ico 0 tc) := (hq.2.1 i).2.1
  have hdiff : DifferentiableOn ℝ (q i) (Set.Ico 0 tc) :=
    ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 tc)).mp hc2).1
  have hmem : Set.Ico 0 tc ∈ nhds t :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Set.Ioo_subset_Ico_self
  have heq : deriv (q i) t = vel q tc i t := by
    unfold vel
    exact (derivWithin_of_mem_nhds hmem).symm
  rw [← heq]
  exact (hdiff.differentiableAt hmem).hasDerivAt

lemma vel_eq_deriv_on_Ioo {m : Fin 3 → ℝ} {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) (i : Fin 3) {t : ℝ} (ht : t ∈ Set.Ioo 0 tc) :
    vel q tc i t = deriv (q i) t :=
  (pos_hasDerivAt hq i ht).deriv.symm

lemma vel_hasDerivAt {m : Fin 3 → ℝ} {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) (i : Fin 3) {t : ℝ} (ht : t ∈ Set.Ioo 0 tc) :
    HasDerivAt (vel q tc i)
      (∑ j ∈ Finset.univ.erase i, (m j / separation q i j t ^ 3) • (q j t - q i t)) t := by
  have hc2 : ContDiffOn ℝ (1 + 1) (q i) (Set.Ico 0 tc) := (hq.2.1 i).2.1
  have hc1 : ContDiffOn ℝ 1 (vel q tc i) (Set.Ico 0 tc) :=
    ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 tc)).mp hc2).2.2
  have hdiff : DifferentiableOn ℝ (vel q tc i) (Set.Ico 0 tc) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ico 0 tc)).mp hc1).1
  have hmem : Set.Ico 0 tc ∈ nhds t :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Set.Ioo_subset_Ico_self
  have hdv : HasDerivAt (vel q tc i) (deriv (vel q tc i) t) t :=
    (hdiff.differentiableAt hmem).hasDerivAt
  have hev : vel q tc i =ᶠ[nhds t] deriv (q i) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) (fun x hx => vel_eq_deriv_on_Ioo hq i hx)
  rw [hev.deriv_eq, hq.2.2.2.2 t ht i] at hdv
  exact hdv

lemma separation_pos {m : Fin 3 → ℝ} {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) {t : ℝ} (ht : t ∈ Set.Ico 0 tc) {i j : Fin 3} (hij : i ≠ j) :
    0 < separation q i j t := by
  unfold separation
  rw [dist_pos]
  exact (hq.2.2.1 t ht).injective.ne hij

lemma separation_symm (q : Positions) (i j : Fin 3) (t : ℝ) :
    separation q i j t = separation q j i t :=
  dist_comm _ _

lemma separation_continuousOn {m : Fin 3 → ℝ} {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) (i j : Fin 3) :
    ContinuousOn (separation q i j) (Set.Ico 0 tc) :=
  continuous_dist.comp_continuousOn
    (((hq.2.1 i).1.mono Set.Ico_subset_Icc_self).prodMk ((hq.2.1 j).1.mono Set.Ico_subset_Icc_self))

lemma hasDerivAt_inner_right {f : ℝ → Space} {f' : Space} {t : ℝ} (e : Space)
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun x => ⟪f x, e⟫) ⟪f', e⟫ t := by
  have h := ((innerSL ℝ e).hasFDerivAt (x := f t)).comp_hasDerivAt t hf
  have hfn : (innerSL ℝ e ∘ f) = fun x => ⟪f x, e⟫ := by
    ext x; simp [Function.comp, innerSL_apply_apply, real_inner_comm]
  rw [hfn, innerSL_apply_apply, real_inner_comm] at h
  exact h

noncomputable def projPos (q : Positions) (c e : Space) (i : Fin 3) (t : ℝ) : ℝ :=
  ⟪q i t - c, e⟫

noncomputable def projVel (q : Positions) (tc : ℝ) (e : Space) (i : Fin 3) (t : ℝ) : ℝ :=
  ⟪vel q tc i t, e⟫

lemma projPos_continuousOn {m : Fin 3 → ℝ} {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) (c e : Space) (i : Fin 3) :
    ContinuousOn (projPos q c e i) (Set.Ico 0 tc) :=
  (((hq.2.1 i).1.mono Set.Ico_subset_Icc_self).sub continuousOn_const).inner continuousOn_const

lemma projVel_continuousOn {m : Fin 3 → ℝ} {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) (e : Space) (i : Fin 3) :
    ContinuousOn (projVel q tc e i) (Set.Ico 0 tc) :=
  (vel_continuousOn hq i).inner continuousOn_const

lemma projVel_zero {m : Fin 3 → ℝ} {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) (e : Space) (i : Fin 3) :
    projVel q tc e i 0 = 0 := by
  simp [projVel, vel_zero hq i]

lemma projPos_hasDerivAt {m : Fin 3 → ℝ} {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) (c e : Space) (i : Fin 3) {t : ℝ} (ht : t ∈ Set.Ioo 0 tc) :
    HasDerivAt (projPos q c e i) (projVel q tc e i t) t := by
  have h1 : HasDerivAt (fun x => q i x - c) (vel q tc i t) t := by
    simpa only [sub_zero] using (pos_hasDerivAt hq i ht).fun_sub (hasDerivAt_const t c)
  exact hasDerivAt_inner_right e h1

lemma projVel_hasDerivAt {m : Fin 3 → ℝ} {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) (c e : Space) (i : Fin 3) {t : ℝ} (ht : t ∈ Set.Ioo 0 tc) :
    HasDerivAt (projVel q tc e i)
      (∑ j ∈ Finset.univ.erase i,
        (m j / separation q i j t ^ 3) * (projPos q c e j t - projPos q c e i t)) t := by
  have h1 := hasDerivAt_inner_right e (vel_hasDerivAt hq i ht)
  have heq : ⟪∑ j ∈ Finset.univ.erase i, (m j / separation q i j t ^ 3) • (q j t - q i t), e⟫ =
      ∑ j ∈ Finset.univ.erase i,
        (m j / separation q i j t ^ 3) * (projPos q c e j t - projPos q c e i t) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left]
    have hsub : q j t - q i t = (q j t - c) - (q i t - c) := by abel
    rw [hsub, inner_sub_left]
    rfl
  rw [heq] at h1
  exact h1

lemma sum_ode_force_zero {m : Fin 3 → ℝ} {q : Positions} (c e : Space) (t : ℝ) :
    ∑ i : Fin 3, m i *
      (∑ j ∈ Finset.univ.erase i,
        (m j / separation q i j t ^ 3) * (projPos q c e j t - projPos q c e i t)) = 0 := by
  simp only [Fin.sum_univ_three, Finset.sum_erase_eq_sub, Finset.mem_univ]
  have h01 := separation_symm q 0 1 t
  have h02 := separation_symm q 0 2 t
  have h12 := separation_symm q 1 2 t
  simp only [sub_self, mul_zero, sub_zero]
  rw [h01, h02, h12]
  ring

lemma cm_conservation {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) (e : Space) :
    let M := ∑ i : Fin 3, m i
    let cm₀ := M⁻¹ • ∑ i : Fin 3, m i • q i 0
    (∀ t ∈ Set.Ico 0 tc, ∑ i : Fin 3, m i * projVel q tc e i t = 0) ∧
    (∀ t ∈ Set.Ico 0 tc, ∑ i : Fin 3, m i * projPos q cm₀ e i t = 0) := by
  intro M cm₀
  have hM_pos : 0 < M := by
    simp only [M, Fin.sum_univ_three]
    linarith [hm 0, hm 1, hm 2]
  have hvel_zero : ∀ t ∈ Set.Ico 0 tc, ∑ i : Fin 3, m i * projVel q tc e i t = 0 := by
    let F : ℝ → ℝ := fun t => ∑ i : Fin 3, m i * projVel q tc e i t
    have hF_cont : ContinuousOn F (Set.Ico 0 tc) :=
      continuousOn_finsetSum _ fun i _ =>
        continuousOn_const.mul (projVel_continuousOn hq e i)
    have hF_deriv : ∀ t ∈ Set.Ioo 0 tc, HasDerivAt F 0 t := by
      intro t ht
      have h1 : HasDerivAt F
          (∑ i : Fin 3, m i *
            (∑ j ∈ Finset.univ.erase i,
              (m j / separation q i j t ^ 3) * (projPos q cm₀ e j t - projPos q cm₀ e i t))) t := by
        simpa [F] using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
          (projVel_hasDerivAt hq cm₀ e i ht).const_mul (m i)
      rwa [sum_ode_force_zero cm₀ e t] at h1
    have hF0 : F 0 = 0 := by
      simp [F, projVel_zero hq e]
    intro t ht
    change F t = 0
    rw [eq_const_of_deriv_eq_zero_Ico hF_cont hF_deriv t ht, hF0]
  refine ⟨hvel_zero, ?_⟩
  let G : ℝ → ℝ := fun t => ∑ i : Fin 3, m i * projPos q cm₀ e i t
  have hG_cont : ContinuousOn G (Set.Ico 0 tc) :=
    continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul (projPos_continuousOn hq cm₀ e i)
  have hG_deriv : ∀ t ∈ Set.Ioo 0 tc, HasDerivAt G 0 t := by
    intro t ht
    have h1 : HasDerivAt G (∑ i : Fin 3, m i * projVel q tc e i t) t := by
      simpa [G] using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
        (projPos_hasDerivAt hq cm₀ e i ht).const_mul (m i)
    rwa [hvel_zero t (Set.Ioo_subset_Ico_self ht)] at h1
  have hG0 : G 0 = 0 := by
    have hsum : ∑ i : Fin 3, m i * ⟪q i 0 - cm₀, e⟫ =
        ⟪(∑ i : Fin 3, m i • q i 0) - M • cm₀, e⟫ := by
      simp only [inner_sub_left, sum_inner, real_inner_smul_left, Finset.sum_sub_distrib,
        mul_sub, ← Finset.sum_mul, M]
    have hcm : M • cm₀ = ∑ i : Fin 3, m i • q i 0 := by
      simp only [cm₀, smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]
    simp only [G, projPos, hsum, hcm, sub_self, inner_zero_left]
  intro t ht
  change G t = 0
  rw [eq_const_of_deriv_eq_zero_Ico hG_cont hG_deriv t ht, hG0]

lemma planarity_zero {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) (c e : Space)
    (hz0 : ∀ i : Fin 3, projPos q c e i 0 = 0) :
    ∀ t ∈ Set.Ico 0 tc, ∀ i : Fin 3, projPos q c e i t = 0 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · exact hz0
  · let T := t
    have hT_pos : 0 < T := htpos
    have hT_lt : T < tc := ht.2
    have hsub : Set.Icc 0 T ⊆ Set.Ico 0 tc := fun x hx => ⟨hx.1, hx.2.trans_lt hT_lt⟩
    have hpair_bdd : ∀ i j : Fin 3, i ≠ j →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc 0 T, m j / separation q i j s ^ 3 ≤ C := by
      intro i j hij
      have hcont : ContinuousOn (fun s => m j / separation q i j s ^ 3) (Set.Icc 0 T) :=
        continuousOn_const.div (((separation_continuousOn hq i j).mono hsub).pow 3)
          (fun s hs => pow_ne_zero 3 (separation_pos hq (hsub hs) hij).ne')
      obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT_pos.le) hcont
      refine ⟨max 0 (m j / separation q i j s₀ ^ 3), le_max_left _ _, fun s hs => ?_⟩
      exact (hs₀ hs).trans (le_max_right _ _)
    obtain ⟨C01, hC01_nn, hC01⟩ := hpair_bdd 0 1 (by decide)
    obtain ⟨C02, hC02_nn, hC02⟩ := hpair_bdd 0 2 (by decide)
    obtain ⟨C10, hC10_nn, hC10⟩ := hpair_bdd 1 0 (by decide)
    obtain ⟨C12, hC12_nn, hC12⟩ := hpair_bdd 1 2 (by decide)
    obtain ⟨C20, hC20_nn, hC20⟩ := hpair_bdd 2 0 (by decide)
    obtain ⟨C21, hC21_nn, hC21⟩ := hpair_bdd 2 1 (by decide)
    let C := C01 + C02 + C10 + C12 + C20 + C21
    have hC_nn : 0 ≤ C := by linarith
    let z := projPos q c e
    let vz := projVel q tc e
    let g : ℝ → ℝ := fun s => ∑ i : Fin 3, (z i s ^ 2 + vz i s ^ 2)
    let az : Fin 3 → ℝ → ℝ := fun i s =>
      ∑ j ∈ Finset.univ.erase i, (m j / separation q i j s ^ 3) * (z j s - z i s)
    let dg : ℝ → ℝ := fun s => ∑ i : Fin 3, (2 * z i s * vz i s + 2 * vz i s * az i s)
    have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
      continuousOn_finsetSum _ fun i _ =>
        (((projPos_continuousOn hq c e i).mono hsub).pow 2).add
          (((projVel_continuousOn hq e i).mono hsub).pow 2)
    have hg0 : g 0 = 0 := by
      simp [g, z, vz, hz0, projVel_zero hq e]
    have hgnn : ∀ s ∈ Set.Icc 0 T, 0 ≤ g s :=
      fun s _ => Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hg_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt g (dg s) s := by
      intro s hs
      have hs' : s ∈ Set.Ioo 0 tc := ⟨hs.1, hs.2.trans hT_lt⟩
      have hterm : ∀ i : Fin 3, HasDerivAt (fun x => z i x ^ 2 + vz i x ^ 2)
          (2 * z i s * vz i s + 2 * vz i s * az i s) s := by
        intro i
        have h1 := (projPos_hasDerivAt hq c e i hs').fun_pow 2
        have h2 := (projVel_hasDerivAt hq c e i hs').fun_pow 2
        exact hasDerivAt_congr_deriv (h1.fun_add h2) (by dsimp [z, vz, az]; ring)
      simpa [g, dg] using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i
    have hbound : ∀ s ∈ Set.Ioo 0 T, dg s ≤ (1 + 6 * C) * g s := by
      intro s hs
      have hs_cc : s ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self hs
      have hs_co : s ∈ Set.Ico 0 tc := hsub hs_cc
      have hterm_le : ∀ i j : Fin 3, i ≠ j →
          2 * vz i s * ((m j / separation q i j s ^ 3) * (z j s - z i s)) ≤
            C * (2 * vz i s ^ 2 + z j s ^ 2 + z i s ^ 2) := by
        intro i j hij
        have hcoeff_nn : 0 ≤ m j / separation q i j s ^ 3 :=
          div_nonneg (hm j).le (pow_nonneg (separation_pos hq hs_co hij).le 3)
        have hcoeff_le : m j / separation q i j s ^ 3 ≤ C := by
          fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
            first | linarith [hC01 s hs_cc] | linarith [hC02 s hs_cc] |
                    linarith [hC10 s hs_cc] | linarith [hC12 s hs_cc] |
                    linarith [hC20 s hs_cc] | linarith [hC21 s hs_cc]
        have hsq : 2 * vz i s * (z j s - z i s) ≤ 2 * vz i s ^ 2 + z j s ^ 2 + z i s ^ 2 := by
          nlinarith [sq_nonneg (vz i s - z j s), sq_nonneg (vz i s + z i s)]
        have hnn_rhs : 0 ≤ 2 * vz i s ^ 2 + z j s ^ 2 + z i s ^ 2 := by positivity
        calc 2 * vz i s * ((m j / separation q i j s ^ 3) * (z j s - z i s))
            = (m j / separation q i j s ^ 3) * (2 * vz i s * (z j s - z i s)) := by ring
          _ ≤ (m j / separation q i j s ^ 3) * (2 * vz i s ^ 2 + z j s ^ 2 + z i s ^ 2) :=
              mul_le_mul_of_nonneg_left hsq hcoeff_nn
          _ ≤ C * (2 * vz i s ^ 2 + z j s ^ 2 + z i s ^ 2) :=
              mul_le_mul_of_nonneg_right hcoeff_le hnn_rhs
      have h01 := hterm_le 0 1 (by decide)
      have h02 := hterm_le 0 2 (by decide)
      have h10 := hterm_le 1 0 (by decide)
      have h12 := hterm_le 1 2 (by decide)
      have h20 := hterm_le 2 0 (by decide)
      have h21 := hterm_le 2 1 (by decide)
      simp only [dg, g, az, Fin.sum_univ_three, Finset.sum_erase_eq_sub, Finset.mem_univ,
        sub_self, mul_zero, sub_zero]
      nlinarith [sq_nonneg (z 0 s - vz 0 s), sq_nonneg (z 1 s - vz 1 s),
        sq_nonneg (z 2 s - vz 2 s), sq_nonneg (z 0 s), sq_nonneg (z 1 s), sq_nonneg (z 2 s),
        sq_nonneg (vz 0 s), sq_nonneg (vz 1 s), sq_nonneg (vz 2 s)]
    have hgT : g T = 0 := gronwall_zero_Icc hT_pos hg_cont hg0 hgnn hg_deriv hbound T ⟨hT_pos.le, le_rfl⟩
    intro i
    have hle : z i T ^ 2 + vz i T ^ 2 ≤ g T :=
      Finset.single_le_sum (f := fun k => z k T ^ 2 + vz k T ^ 2)
        (fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
    rw [hgT] at hle
    nlinarith [sq_nonneg (vz i T)]

-- ============================================================================
-- Section 3: Explicit Orthonormal Frame in Space = EuclideanSpace ℝ (Fin 3)
-- ============================================================================

noncomputable def cross3 (a b : Space) : Space :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma inner_eq_sum3 (u v : Space) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

lemma cross3_inner_left (a b : Space) : ⟪cross3 a b, a⟫ = 0 := by
  rw [inner_eq_sum3]
  simp [cross3]
  ring

lemma cross3_inner_right (a b : Space) : ⟪cross3 a b, b⟫ = 0 := by
  rw [inner_eq_sum3]
  simp [cross3]
  ring

lemma cross3_inner_self (a b : Space) :
    ⟪cross3 a b, cross3 a b⟫ = ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2 := by
  rw [inner_eq_sum3, inner_eq_sum3, inner_eq_sum3, inner_eq_sum3]
  simp [cross3]
  ring

lemma parseval_orthonormal3 {e₁ e₂ e₃ : Space}
    (h11 : ⟪e₁, e₁⟫ = 1) (h22 : ⟪e₂, e₂⟫ = 1) (h33 : ⟪e₃, e₃⟫ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0) (w : Space) :
    w = ⟪w, e₁⟫ • e₁ + ⟪w, e₂⟫ • e₂ + ⟪w, e₃⟫ • e₃ := by
  let O : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k l => (![e₁, e₂, e₃] l) k
  have hOtO : O.transpose * O = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, O, Matrix.one_apply,
      Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, ite_true]
    · rw [← inner_eq_sum3]; exact h11
    · rw [if_neg (by decide), ← inner_eq_sum3]; exact h12
    · rw [if_neg (by decide), ← inner_eq_sum3]; exact h13
    · rw [if_neg (by decide), ← inner_eq_sum3, real_inner_comm]; exact h12
    · rw [← inner_eq_sum3]; exact h22
    · rw [if_neg (by decide), ← inner_eq_sum3]; exact h23
    · rw [if_neg (by decide), ← inner_eq_sum3, real_inner_comm]; exact h13
    · rw [if_neg (by decide), ← inner_eq_sum3, real_inner_comm]; exact h23
    · rw [← inner_eq_sum3]; exact h33
  have hOOt : O * O.transpose = 1 := mul_eq_one_comm.mp hOtO
  ext k
  have hk := fun l => congr_fun (congr_fun hOOt k) l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, O, Matrix.one_apply,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_sum3]
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  fin_cases k <;> simp [Fin.ext_iff] at h0 h1 h2 ⊢ <;>
    linear_combination -w 0 * h0 - w 1 * h1 - w 2 * h2

lemma exists_planar_frame {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) :
    let M := ∑ i : Fin 3, m i
    let cm₀ := M⁻¹ • ∑ i : Fin 3, m i • q i 0
    ∃ e₁ e₂ : Space,
      ⟪e₁, e₁⟫ = 1 ∧ ⟪e₂, e₂⟫ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      ∀ t ∈ Set.Ico 0 tc, ∀ i : Fin 3,
        q i t - cm₀ = projPos q cm₀ e₁ i t • e₁ + projPos q cm₀ e₂ i t • e₂ := by
  intro M cm₀
  have hM_pos : 0 < M := by
    simp only [M, Fin.sum_univ_three]
    linarith [hm 0, hm 1, hm 2]
  have hind0 : AffineIndependent ℝ (fun i => q i 0) := hq.2.2.1 0 ⟨le_rfl, hq.1⟩
  let v₁ : Space := q 1 0 - q 0 0
  let v₂ : Space := q 2 0 - q 0 0
  have hv₁_ne : v₁ ≠ 0 := sub_ne_zero.mpr (hind0.injective.ne (by decide))
  have hv₁_norm : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁_ne
  let e₁ : Space := ‖v₁‖⁻¹ • v₁
  have he₁_one : ⟪e₁, e₁⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    dsimp only [e₁]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv₁_norm]
    field_simp [hv₁_norm.ne']
  let u₂ : Space := v₂ - ⟪v₂, e₁⟫ • e₁
  have hu₂_ne : u₂ ≠ 0 := by
    intro hu₂_zero
    have hv₂_eq : v₂ = (⟪v₂, e₁⟫ * ‖v₁‖⁻¹) • v₁ := by
      have hsub := sub_eq_zero.mp hu₂_zero
      simp only [e₁, smul_smul] at hsub
      exact hsub
    let c := ⟪v₂, e₁⟫ * ‖v₁‖⁻¹
    let w : Fin 3 → ℝ := ![c - 1, -c, 1]
    have hw0 : ∑ i : Fin 3, w i = 0 := by
      simp [w, Fin.sum_univ_three]; ring
    have hw1 : ∑ i : Fin 3, w i • q i 0 = 0 := by
      simp only [w, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have hrew : (c - 1) • q 0 0 + (-c) • q 1 0 + (1 : ℝ) • q 2 0 = v₂ - c • v₁ := by
        simp only [v₁, v₂, smul_sub, sub_smul, neg_smul, one_smul]
        abel
      rw [hrew, hv₂_eq, sub_self]
    have h2 : w 2 = 0 := hind0.eq_zero_of_sum_eq_zero hw0 hw1 2 (Finset.mem_univ 2)
    simp [w] at h2
  have hu₂_norm : 0 < ‖u₂‖ := norm_pos_iff.mpr hu₂_ne
  let e₂ : Space := ‖u₂‖⁻¹ • u₂
  have he₂_one : ⟪e₂, e₂⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    dsimp only [e₂]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu₂_norm]
    field_simp [hu₂_norm.ne']
  have he₁₂ : ⟪e₁, e₂⟫ = 0 := by
    rw [real_inner_comm]
    simp only [e₂, u₂, real_inner_smul_left, inner_sub_left, he₁_one, mul_one, sub_self, mul_zero]
  let e₃ : Space := cross3 e₁ e₂
  have he₁₃ : ⟪e₁, e₃⟫ = 0 := by rw [real_inner_comm]; exact cross3_inner_left e₁ e₂
  have he₂₃ : ⟪e₂, e₃⟫ = 0 := by rw [real_inner_comm]; exact cross3_inner_right e₁ e₂
  have he₃₃ : ⟪e₃, e₃⟫ = 1 := by
    rw [cross3_inner_self, he₁_one, he₂_one, he₁₂]; ring
  have hv₁_e₃ : ⟪v₁, e₃⟫ = 0 := by
    have hv₁_eq : v₁ = ‖v₁‖ • e₁ := by
      dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hv₁_norm.ne', one_smul]
    rw [hv₁_eq, real_inner_smul_left, he₁₃, mul_zero]
  have hv₂_e₃ : ⟪v₂, e₃⟫ = 0 := by
    have hu : u₂ = ‖u₂‖ • e₂ := by
      dsimp only [e₂]; rw [smul_smul, mul_inv_cancel₀ hu₂_norm.ne', one_smul]
    have hv₂_eq : v₂ = ‖u₂‖ • e₂ + ⟪v₂, e₁⟫ • e₁ := eq_add_of_sub_eq hu
    have h1 : ⟪‖u₂‖ • e₂, e₃⟫ = 0 := by rw [real_inner_smul_left, he₂₃, mul_zero]
    have h2 : ⟪⟪v₂, e₁⟫ • e₁, e₃⟫ = 0 := by rw [real_inner_smul_left, he₁₃, mul_zero]
    rw [hv₂_eq, inner_add_left, h1, h2, add_zero]
  have hq0_e₃ : ∀ i : Fin 3, ⟪q i 0, e₃⟫ = ⟪q 0 0, e₃⟫ := by
    intro i
    fin_cases i
    · rfl
    · have hsub : ⟪q 1 0, e₃⟫ - ⟪q 0 0, e₃⟫ = 0 := by rwa [← inner_sub_left]
      show ⟪q 1 0, e₃⟫ = ⟪q 0 0, e₃⟫; linarith
    · have hsub : ⟪q 2 0, e₃⟫ - ⟪q 0 0, e₃⟫ = 0 := by rwa [← inner_sub_left]
      show ⟪q 2 0, e₃⟫ = ⟪q 0 0, e₃⟫; linarith
  have hz0 : ∀ i : Fin 3, projPos q cm₀ e₃ i 0 = 0 := by
    intro i
    simp only [projPos, inner_sub_left, cm₀, real_inner_smul_left, sum_inner, hq0_e₃]
    rw [← Finset.sum_mul, show (∑ x : Fin 3, m x) = M from rfl, ← mul_assoc,
      inv_mul_cancel₀ hM_pos.ne', one_mul, sub_self]
  have hz_all := planarity_zero hm hq cm₀ e₃ hz0
  refine ⟨e₁, e₂, he₁_one, he₂_one, he₁₂, fun t ht i => ?_⟩
  have hp := parseval_orthonormal3 he₁_one he₂_one he₃₃ he₁₂ he₁₃ he₂₃ (q i t - cm₀)
  have h3 : ⟪q i t - cm₀, e₃⟫ = 0 := hz_all t ht i
  rw [h3, zero_smul, add_zero] at hp
  exact hp

-- ============================================================================
-- Section 4: 2D Coordinate Algebra & Affine Independence
-- ============================================================================

lemma sep_sq_2d {e₁ e₂ : Space} (h11 : ⟪e₁, e₁⟫ = 1) (h22 : ⟪e₂, e₂⟫ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    {p q c : Space} {x₁ y₁ x₂ y₂ : ℝ}
    (hp : p - c = x₁ • e₁ + y₁ • e₂) (hq : q - c = x₂ • e₁ + y₂ • e₂) :
    dist p q ^ 2 = (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 := by
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have hsub : p - q = (x₁ - x₂) • e₁ + (y₁ - y₂) • e₂ := by
    have : p - q = (p - c) - (q - c) := by abel
    rw [this, hp, hq]
    module
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, hsub]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h11, h22, h12, h21]
  ring

lemma fin3_sum_abc {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Fin 3 → ℝ) :
    ∑ i : Fin 3, f i = f a + f b + f c := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    omega
  rw [huniv, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]

lemma fin3_erase_eq {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Finset.univ.erase a = {b, c} := by
  ext k
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
  omega

lemma affine_indep_2d {m : Fin 3 → ℝ} {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) {c e₁ e₂ : Space}
    {t : ℝ} (ht : t ∈ Set.Ico 0 tc)
    (hrep : ∀ i : Fin 3, q i t - c = projPos q c e₁ i t • e₁ + projPos q c e₂ i t • e₂)
    (w : Fin 3 → ℝ) (hw0 : ∑ i : Fin 3, w i = 0)
    (hwx : ∑ i : Fin 3, w i * projPos q c e₁ i t = 0)
    (hwy : ∑ i : Fin 3, w i * projPos q c e₂ i t = 0) :
    ∀ i : Fin 3, w i = 0 := by
  have hcomb : ∑ i : Fin 3, w i • q i t = 0 := by
    have h1 : ∑ i : Fin 3, w i • (q i t - c) = 0 := by
      simp only [hrep, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
        hwx, hwy, zero_smul, add_zero]
    have h2 : ∑ i : Fin 3, w i • (q i t - c) = (∑ i : Fin 3, w i • q i t) - (∑ i : Fin 3, w i) • c := by
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [h2, hw0, zero_smul, sub_zero] at h1
    exact h1
  intro i
  exact (hq.2.2.1 t ht).eq_zero_of_sum_eq_zero hw0 hcomb i (Finset.mem_univ i)

lemma cross_2d_ne_zero {x y : Fin 3 → ℝ}
    (hind : ∀ w : Fin 3 → ℝ, (∑ i : Fin 3, w i = 0) →
      (∑ i : Fin 3, w i * x i = 0) → (∑ i : Fin 3, w i * y i = 0) → ∀ i : Fin 3, w i = 0)
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a) ≠ 0 := by
  intro hdet
  by_cases hu1 : x b - x a = 0
  · by_cases hu2 : y b - y a = 0
    · let w : Fin 3 → ℝ := fun k => if k = a then -1 else if k = b then 1 else 0
      have hw0 : ∑ i : Fin 3, w i = 0 := by
        rw [fin3_sum_abc hab hac hbc]
        simp [w, hab.symm, hac.symm, hbc.symm]
      have hwx : ∑ i : Fin 3, w i * x i = 0 := by
        rw [fin3_sum_abc hab hac hbc]
        simp [w, hab.symm, hac.symm, hbc.symm]
        linarith
      have hwy : ∑ i : Fin 3, w i * y i = 0 := by
        rw [fin3_sum_abc hab hac hbc]
        simp [w, hab.symm, hac.symm, hbc.symm]
        linarith
      have hb := hind w hw0 hwx hwy b
      simp [w, hab.symm] at hb
    · let w : Fin 3 → ℝ := fun k =>
        if k = a then (y b - y a) - (y c - y a) else if k = b then y c - y a else -(y b - y a)
      have hw0 : ∑ i : Fin 3, w i = 0 := by
        rw [fin3_sum_abc hab hac hbc]
        simp [w, hab.symm, hac.symm, hbc.symm]
      have hwx : ∑ i : Fin 3, w i * x i = 0 := by
        rw [fin3_sum_abc hab hac hbc]
        simp [w, hab.symm, hac.symm, hbc.symm]
        nlinarith
      have hwy : ∑ i : Fin 3, w i * y i = 0 := by
        rw [fin3_sum_abc hab hac hbc]
        simp [w, hab.symm, hac.symm, hbc.symm]
        ring
      have hc := hind w hw0 hwx hwy c
      simp [w, hac.symm, hbc.symm] at hc
      exact hu2 (by linarith)
  · let w : Fin 3 → ℝ := fun k =>
      if k = a then (x b - x a) - (x c - x a) else if k = b then x c - x a else -(x b - x a)
    have hw0 : ∑ i : Fin 3, w i = 0 := by
      rw [fin3_sum_abc hab hac hbc]
      simp [w, hab.symm, hac.symm, hbc.symm]
    have hwx : ∑ i : Fin 3, w i * x i = 0 := by
      rw [fin3_sum_abc hab hac hbc]
      simp [w, hab.symm, hac.symm, hbc.symm]
      ring
    have hwy : ∑ i : Fin 3, w i * y i = 0 := by
      rw [fin3_sum_abc hab hac hbc]
      simp [w, hab.symm, hac.symm, hbc.symm]
      nlinarith
    have hc := hind w hw0 hwx hwy c
    simp [w, hac.symm, hbc.symm] at hc
    exact hu1 (by linarith)

-- ============================================================================
-- Section 5: Question 1 (Monotonic Decrease of Moment of Inertia)
-- ============================================================================

lemma force_quad_neg {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) {c e₁ e₂ : Space}
    {t : ℝ} (ht : t ∈ Set.Ico 0 tc)
    (hrep : ∀ i : Fin 3, q i t - c = projPos q c e₁ i t • e₁ + projPos q c e₂ i t • e₂)
    {w₁ w₂ : ℝ} (hw : w₁ ≠ 0 ∨ w₂ ≠ 0) :
    let x := projPos q c e₁;
    let y := projPos q c e₂;
    -(m 0 * m 1 / separation q 0 1 t ^ 3 * (w₁ * (x 1 t - x 0 t) + w₂ * (y 1 t - y 0 t)) ^ 2 +
      m 1 * m 2 / separation q 1 2 t ^ 3 * (w₁ * (x 2 t - x 1 t) + w₂ * (y 2 t - y 1 t)) ^ 2 +
      m 0 * m 2 / separation q 0 2 t ^ 3 * (w₁ * (x 2 t - x 0 t) + w₂ * (y 2 t - y 0 t)) ^ 2) < 0 := by
  intro x y
  have hc01 : 0 < m 0 * m 1 / separation q 0 1 t ^ 3 :=
    div_pos (mul_pos (hm 0) (hm 1)) (pow_pos (separation_pos hq ht (by decide)) 3)
  have hc12 : 0 < m 1 * m 2 / separation q 1 2 t ^ 3 :=
    div_pos (mul_pos (hm 1) (hm 2)) (pow_pos (separation_pos hq ht (by decide)) 3)
  have hc02 : 0 < m 0 * m 2 / separation q 0 2 t ^ 3 :=
    div_pos (mul_pos (hm 0) (hm 2)) (pow_pos (separation_pos hq ht (by decide)) 3)
  have hdet : (x 1 t - x 0 t) * (y 2 t - y 0 t) - (y 1 t - y 0 t) * (x 2 t - x 0 t) ≠ 0 :=
    cross_2d_ne_zero (affine_indep_2d hq ht hrep) (by decide) (by decide) (by decide)
  have hnotboth : ¬(w₁ * (x 1 t - x 0 t) + w₂ * (y 1 t - y 0 t) = 0 ∧
      w₁ * (x 2 t - x 0 t) + w₂ * (y 2 t - y 0 t) = 0) := by
    rintro ⟨h1, h2⟩
    rcases hw with hw1 | hw2
    · have : w₁ * ((x 1 t - x 0 t) * (y 2 t - y 0 t) - (y 1 t - y 0 t) * (x 2 t - x 0 t)) = 0 := by
        linear_combination (y 2 t - y 0 t) * h1 - (y 1 t - y 0 t) * h2
      exact hdet ((mul_eq_zero.mp this).resolve_left hw1)
    · have : w₂ * ((x 1 t - x 0 t) * (y 2 t - y 0 t) - (y 1 t - y 0 t) * (x 2 t - x 0 t)) = 0 := by
        linear_combination -(x 2 t - x 0 t) * h1 + (x 1 t - x 0 t) * h2
      exact hdet ((mul_eq_zero.mp this).resolve_left hw2)
  have hpos : 0 <
      m 0 * m 1 / separation q 0 1 t ^ 3 * (w₁ * (x 1 t - x 0 t) + w₂ * (y 1 t - y 0 t)) ^ 2 +
      m 1 * m 2 / separation q 1 2 t ^ 3 * (w₁ * (x 2 t - x 1 t) + w₂ * (y 2 t - y 1 t)) ^ 2 +
      m 0 * m 2 / separation q 0 2 t ^ 3 * (w₁ * (x 2 t - x 0 t) + w₂ * (y 2 t - y 0 t)) ^ 2 := by
    by_cases h1 : w₁ * (x 1 t - x 0 t) + w₂ * (y 1 t - y 0 t) = 0
    · have h2 : w₁ * (x 2 t - x 0 t) + w₂ * (y 2 t - y 0 t) ≠ 0 := fun h2 => hnotboth ⟨h1, h2⟩
      have : 0 < m 0 * m 2 / separation q 0 2 t ^ 3 * (w₁ * (x 2 t - x 0 t) + w₂ * (y 2 t - y 0 t)) ^ 2 :=
        mul_pos hc02 (sq_pos_of_ne_zero h2)
      nlinarith [sq_nonneg (w₁ * (x 1 t - x 0 t) + w₂ * (y 1 t - y 0 t)),
        sq_nonneg (w₁ * (x 2 t - x 1 t) + w₂ * (y 2 t - y 1 t))]
    · have : 0 < m 0 * m 1 / separation q 0 1 t ^ 3 * (w₁ * (x 1 t - x 0 t) + w₂ * (y 1 t - y 0 t)) ^ 2 :=
        mul_pos hc01 (sq_pos_of_ne_zero h1)
      nlinarith [sq_nonneg (w₁ * (x 2 t - x 1 t) + w₂ * (y 2 t - y 1 t)),
        sq_nonneg (w₁ * (x 2 t - x 0 t) + w₂ * (y 2 t - y 0 t))]
  linarith

lemma pmat_hasDerivAt {m : Fin 3 → ℝ} {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) (c ea eb : Space) {t : ℝ} (ht : t ∈ Set.Ioo 0 tc) :
    let xa := projPos q c ea
    let xb := projPos q c eb
    let va := projVel q tc ea
    let vb := projVel q tc eb
    HasDerivAt (fun s => ∑ i : Fin 3, m i * va i s * xb i s)
      ((∑ i : Fin 3, m i * va i t * vb i t) -
        (m 0 * m 1 / separation q 0 1 t ^ 3 * (xa 1 t - xa 0 t) * (xb 1 t - xb 0 t) +
         m 1 * m 2 / separation q 1 2 t ^ 3 * (xa 2 t - xa 1 t) * (xb 2 t - xb 1 t) +
         m 0 * m 2 / separation q 0 2 t ^ 3 * (xa 2 t - xa 0 t) * (xb 2 t - xb 0 t))) t := by
  intro xa xb va vb
  have h1 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    ((projVel_hasDerivAt hq c ea i ht).const_mul (m i)).fun_mul (projPos_hasDerivAt hq c eb i ht)
  refine hasDerivAt_congr_deriv h1 ?_
  simp only [Fin.sum_univ_three, Finset.sum_erase_eq_sub, Finset.mem_univ,
    sub_self, mul_zero, sub_zero, xa, xb, va, vb]
  rw [separation_symm q 1 0 t, separation_symm q 2 0 t, separation_symm q 2 1 t]
  ring

set_option maxHeartbeats 400000 in
lemma question1 {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) {q : Positions} {tc : ℝ}
    (hq : StartsFromRest m q tc) :
    AntitoneOn (inertia m q) (Set.Ioo 0 tc) := by
  let M : ℝ := ∑ i : Fin 3, m i
  have hM_pos : 0 < M := by
    simp only [M, Fin.sum_univ_three]; linarith [hm 0, hm 1, hm 2]
  let cm₀ : Space := M⁻¹ • ∑ i : Fin 3, m i • q i 0
  obtain ⟨e₁, e₂, he₁, he₂, he₁₂, hrep⟩ := exists_planar_frame hm hq
  let x : Fin 3 → ℝ → ℝ := projPos q cm₀ e₁
  let y : Fin 3 → ℝ → ℝ := projPos q cm₀ e₂
  let vx : Fin 3 → ℝ → ℝ := projVel q tc e₁
  let vy : Fin 3 → ℝ → ℝ := projVel q tc e₂
  have hcm1 := cm_conservation hm hq e₁
  have hcm2 := cm_conservation hm hq e₂
  let p11 : ℝ → ℝ := fun t => ∑ i : Fin 3, m i * vx i t * x i t
  let p12 : ℝ → ℝ := fun t => ∑ i : Fin 3, m i * vx i t * y i t
  let p21 : ℝ → ℝ := fun t => ∑ i : Fin 3, m i * vy i t * x i t
  let p22 : ℝ → ℝ := fun t => ∑ i : Fin 3, m i * vy i t * y i t
  let f11 : ℝ → ℝ := fun t =>
    -(m 0 * m 1 / separation q 0 1 t ^ 3 * (x 1 t - x 0 t) ^ 2 +
      m 1 * m 2 / separation q 1 2 t ^ 3 * (x 2 t - x 1 t) ^ 2 +
      m 0 * m 2 / separation q 0 2 t ^ 3 * (x 2 t - x 0 t) ^ 2)
  let f12 : ℝ → ℝ := fun t =>
    -(m 0 * m 1 / separation q 0 1 t ^ 3 * (x 1 t - x 0 t) * (y 1 t - y 0 t) +
      m 1 * m 2 / separation q 1 2 t ^ 3 * (x 2 t - x 1 t) * (y 2 t - y 1 t) +
      m 0 * m 2 / separation q 0 2 t ^ 3 * (x 2 t - x 0 t) * (y 2 t - y 0 t))
  let f22 : ℝ → ℝ := fun t =>
    -(m 0 * m 1 / separation q 0 1 t ^ 3 * (y 1 t - y 0 t) ^ 2 +
      m 1 * m 2 / separation q 1 2 t ^ 3 * (y 2 t - y 1 t) ^ 2 +
      m 0 * m 2 / separation q 0 2 t ^ 3 * (y 2 t - y 0 t) ^ 2)
  let dp11 : ℝ → ℝ := fun t => (∑ i : Fin 3, m i * vx i t ^ 2) + f11 t
  let dp12 : ℝ → ℝ := fun t => (∑ i : Fin 3, m i * vx i t * vy i t) + f12 t
  let dp22 : ℝ → ℝ := fun t => (∑ i : Fin 3, m i * vy i t ^ 2) + f22 t
  -- Continuity
  have hc01_c : ContinuousOn (fun t => m 0 * m 1 / separation q 0 1 t ^ 3) (Set.Ico 0 tc) :=
    continuousOn_const.div ((separation_continuousOn hq 0 1).pow 3)
      (fun t ht => pow_ne_zero 3 (separation_pos hq ht (by decide)).ne')
  have hc12_c : ContinuousOn (fun t => m 1 * m 2 / separation q 1 2 t ^ 3) (Set.Ico 0 tc) :=
    continuousOn_const.div ((separation_continuousOn hq 1 2).pow 3)
      (fun t ht => pow_ne_zero 3 (separation_pos hq ht (by decide)).ne')
  have hc02_c : ContinuousOn (fun t => m 0 * m 2 / separation q 0 2 t ^ 3) (Set.Ico 0 tc) :=
    continuousOn_const.div ((separation_continuousOn hq 0 2).pow 3)
      (fun t ht => pow_ne_zero 3 (separation_pos hq ht (by decide)).ne')
  have hp11_c : ContinuousOn p11 (Set.Ico 0 tc) :=
    continuousOn_finsetSum _ fun i _ =>
      (continuousOn_const.mul (projVel_continuousOn hq e₁ i)).mul (projPos_continuousOn hq cm₀ e₁ i)
  have hp12_c : ContinuousOn p12 (Set.Ico 0 tc) :=
    continuousOn_finsetSum _ fun i _ =>
      (continuousOn_const.mul (projVel_continuousOn hq e₁ i)).mul (projPos_continuousOn hq cm₀ e₂ i)
  have hp21_c : ContinuousOn p21 (Set.Ico 0 tc) :=
    continuousOn_finsetSum _ fun i _ =>
      (continuousOn_const.mul (projVel_continuousOn hq e₂ i)).mul (projPos_continuousOn hq cm₀ e₁ i)
  have hp22_c : ContinuousOn p22 (Set.Ico 0 tc) :=
    continuousOn_finsetSum _ fun i _ =>
      (continuousOn_const.mul (projVel_continuousOn hq e₂ i)).mul (projPos_continuousOn hq cm₀ e₂ i)
  have hdp11_c : ContinuousOn dp11 (Set.Ico 0 tc) :=
    (continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul ((projVel_continuousOn hq e₁ i).pow 2)).add
      ((((hc01_c.mul (((projPos_continuousOn hq cm₀ e₁ 1).sub (projPos_continuousOn hq cm₀ e₁ 0)).pow 2)).add
        (hc12_c.mul (((projPos_continuousOn hq cm₀ e₁ 2).sub (projPos_continuousOn hq cm₀ e₁ 1)).pow 2))).add
        (hc02_c.mul (((projPos_continuousOn hq cm₀ e₁ 2).sub (projPos_continuousOn hq cm₀ e₁ 0)).pow 2))).neg)
  have hdp12_c : ContinuousOn dp12 (Set.Ico 0 tc) :=
    (continuousOn_finsetSum _ fun i _ =>
      (continuousOn_const.mul (projVel_continuousOn hq e₁ i)).mul (projVel_continuousOn hq e₂ i)).add
      (((((hc01_c.mul ((projPos_continuousOn hq cm₀ e₁ 1).sub (projPos_continuousOn hq cm₀ e₁ 0))).mul
          ((projPos_continuousOn hq cm₀ e₂ 1).sub (projPos_continuousOn hq cm₀ e₂ 0))).add
        ((hc12_c.mul ((projPos_continuousOn hq cm₀ e₁ 2).sub (projPos_continuousOn hq cm₀ e₁ 1))).mul
          ((projPos_continuousOn hq cm₀ e₂ 2).sub (projPos_continuousOn hq cm₀ e₂ 1)))).add
        ((hc02_c.mul ((projPos_continuousOn hq cm₀ e₁ 2).sub (projPos_continuousOn hq cm₀ e₁ 0))).mul
          ((projPos_continuousOn hq cm₀ e₂ 2).sub (projPos_continuousOn hq cm₀ e₂ 0)))).neg)
  have hdp22_c : ContinuousOn dp22 (Set.Ico 0 tc) :=
    (continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul ((projVel_continuousOn hq e₂ i).pow 2)).add
      ((((hc01_c.mul (((projPos_continuousOn hq cm₀ e₂ 1).sub (projPos_continuousOn hq cm₀ e₂ 0)).pow 2)).add
        (hc12_c.mul (((projPos_continuousOn hq cm₀ e₂ 2).sub (projPos_continuousOn hq cm₀ e₂ 1)).pow 2))).add
        (hc02_c.mul (((projPos_continuousOn hq cm₀ e₂ 2).sub (projPos_continuousOn hq cm₀ e₂ 0)).pow 2))).neg)
  -- Derivatives via pmat_hasDerivAt
  have hp11_d : ∀ t ∈ Set.Ioo 0 tc, HasDerivAt p11 (dp11 t) t := by
    intro t ht
    refine hasDerivAt_congr_deriv (pmat_hasDerivAt hq cm₀ e₁ e₁ ht) ?_
    simp only [dp11, f11, x, vx, Fin.sum_univ_three]; ring
  have hp12_d : ∀ t ∈ Set.Ioo 0 tc, HasDerivAt p12 (dp12 t) t := by
    intro t ht
    refine hasDerivAt_congr_deriv (pmat_hasDerivAt hq cm₀ e₁ e₂ ht) ?_
    simp only [dp12, f12, x, y, vx, vy, Fin.sum_univ_three]; ring
  have hp21_d : ∀ t ∈ Set.Ioo 0 tc, HasDerivAt p21 (dp12 t) t := by
    intro t ht
    refine hasDerivAt_congr_deriv (pmat_hasDerivAt hq cm₀ e₂ e₁ ht) ?_
    simp only [dp12, f12, x, y, vx, vy, Fin.sum_univ_three]; ring
  have hp22_d : ∀ t ∈ Set.Ioo 0 tc, HasDerivAt p22 (dp22 t) t := by
    intro t ht
    refine hasDerivAt_congr_deriv (pmat_hasDerivAt hq cm₀ e₂ e₂ ht) ?_
    simp only [dp22, f22, y, vy, Fin.sum_univ_three]; ring
  -- Symmetry p12 = p21
  have hp12_eq_p21 : ∀ t ∈ Set.Ico 0 tc, p12 t = p21 t := by
    have hc : ContinuousOn (fun s => p12 s - p21 s) (Set.Ico 0 tc) := hp12_c.sub hp21_c
    have hd : ∀ t ∈ Set.Ioo 0 tc, HasDerivAt (fun s => p12 s - p21 s) 0 t := by
      intro t ht
      simpa only [sub_self] using (hp12_d t ht).fun_sub (hp21_d t ht)
    have h0 : p12 0 - p21 0 = 0 := by simp [p12, p21, vx, vy, projVel_zero hq]
    intro t ht
    have hconst := eq_const_of_deriv_eq_zero_Ico hc hd t ht
    linarith
  -- F negative definite quadratic form helper
  have hF_nd : ∀ t ∈ Set.Ico 0 tc, ∀ w₁ w₂ : ℝ, (w₁ ≠ 0 ∨ w₂ ≠ 0) →
      w₁ ^ 2 * f11 t + 2 * w₁ * w₂ * f12 t + w₂ ^ 2 * f22 t < 0 := by
    intro t ht w₁ w₂ hw
    have hlt := force_quad_neg hm hq ht (hrep t ht) hw
    have heq : w₁ ^ 2 * f11 t + 2 * w₁ * w₂ * f12 t + w₂ ^ 2 * f22 t =
        -(m 0 * m 1 / separation q 0 1 t ^ 3 * (w₁ * (x 1 t - x 0 t) + w₂ * (y 1 t - y 0 t)) ^ 2 +
          m 1 * m 2 / separation q 1 2 t ^ 3 * (w₁ * (x 2 t - x 1 t) + w₂ * (y 2 t - y 1 t)) ^ 2 +
          m 0 * m 2 / separation q 0 2 t ^ 3 * (w₁ * (x 2 t - x 0 t) + w₂ * (y 2 t - y 0 t)) ^ 2) := by
      simp only [f11, f12, f22, x, y]; ring
    rwa [heq]
  -- Near-zero condition
  have hdp0 : dp11 0 = f11 0 ∧ dp12 0 = f12 0 ∧ dp22 0 = f22 0 := by
    simp [dp11, dp12, dp22, vx, vy, projVel_zero hq]
  have hf11_0 : f11 0 < 0 := by
    have := hF_nd 0 ⟨le_rfl, hq.1⟩ 1 0 (Or.inl one_ne_zero); linarith
  have hf22_0 : f22 0 < 0 := by
    have := hF_nd 0 ⟨le_rfl, hq.1⟩ 0 1 (Or.inr one_ne_zero); linarith
  have hfdet_0 : 0 < f11 0 * f22 0 - f12 0 ^ 2 := by
    have hlt := hF_nd 0 ⟨le_rfl, hq.1⟩ (-f12 0) (f11 0) (Or.inr hf11_0.ne)
    have hfac : (-f12 0) ^ 2 * f11 0 + 2 * (-f12 0) * f11 0 * f12 0 + f11 0 ^ 2 * f22 0 =
        f11 0 * (f11 0 * f22 0 - f12 0 ^ 2) := by ring
    rw [hfac] at hlt
    exact pos_of_mul_neg_right hlt hf11_0.le
  have hnear0 : ∃ δ ∈ Set.Ioo 0 tc, ∀ t ∈ Set.Ioo 0 δ,
      p11 t + p22 t < 0 ∧ 0 < p11 t * p22 t - p12 t ^ 2 :=
    negdef_near_zero hq.1 hp11_c hp12_c hp22_c
      (by simp [p11, vx, projVel_zero hq]) (by simp [p12, vx, projVel_zero hq])
      (by simp [p22, vy, projVel_zero hq])
      hp11_d hp12_d hp22_d
      (hdp11_c 0 ⟨le_rfl, hq.1⟩) (hdp12_c 0 ⟨le_rfl, hq.1⟩) (hdp22_c 0 ⟨le_rfl, hq.1⟩)
      (by linarith [hdp0.1, hdp0.2.2])
      (by rw [hdp0.1, hdp0.2.1, hdp0.2.2]; exact hfdet_0)
  -- Kernel condition for bootstrap
  have hker_neg : ∀ t ∈ Set.Ioo 0 tc, ∀ w₁ w₂ : ℝ, (w₁ ≠ 0 ∨ w₂ ≠ 0) →
      p11 t * w₁ + p12 t * w₂ = 0 → p12 t * w₁ + p22 t * w₂ = 0 →
      w₁ ^ 2 * dp11 t + 2 * w₁ * w₂ * dp12 t + w₂ ^ 2 * dp22 t < 0 := by
    intro t ht w₁ w₂ hw hker1 hker2
    have ht_co := Set.Ioo_subset_Ico_self ht
    have hv_zero : ∀ i : Fin 3, w₁ * vx i t + w₂ * vy i t = 0 := by
      let c : Fin 3 → ℝ := fun i => m i * (w₁ * vx i t + w₂ * vy i t)
      have hc0 : ∑ i : Fin 3, c i = 0 := by
        have h1 := hcm1.1 t ht_co
        have h2 := hcm2.1 t ht_co
        simp only [c, vx, vy, Fin.sum_univ_three] at h1 h2 ⊢
        linear_combination w₁ * h1 + w₂ * h2
      have hcx : ∑ i : Fin 3, c i * x i t = 0 := by
        have hsym := hp12_eq_p21 t ht_co
        have hexp : ∑ i : Fin 3, c i * x i t = w₁ * p11 t + w₂ * p21 t := by
          simp only [c, p11, p21, Fin.sum_univ_three]; ring
        rw [hexp, ← hsym]; linarith
      have hcy : ∑ i : Fin 3, c i * y i t = 0 := by
        have hexp : ∑ i : Fin 3, c i * y i t = w₁ * p12 t + w₂ * p22 t := by
          simp only [c, p12, p22, Fin.sum_univ_three]; ring
        rw [hexp]; linarith
      intro i
      have hci := affine_indep_2d hq ht_co (hrep t ht_co) c hc0 hcx hcy i
      exact (mul_eq_zero.mp hci).resolve_left (hm i).ne'
    have hd_eq : w₁ ^ 2 * dp11 t + 2 * w₁ * w₂ * dp12 t + w₂ ^ 2 * dp22 t =
        (∑ i : Fin 3, m i * (w₁ * vx i t + w₂ * vy i t) ^ 2) +
        (w₁ ^ 2 * f11 t + 2 * w₁ * w₂ * f12 t + w₂ ^ 2 * f22 t) := by
      simp only [dp11, dp12, dp22, Fin.sum_univ_three]; ring
    rw [hd_eq]
    have hsum0 : ∑ i : Fin 3, m i * (w₁ * vx i t + w₂ * vy i t) ^ 2 = 0 := by simp [hv_zero]
    rw [hsum0, zero_add]
    exact hF_nd t ht_co w₁ w₂ hw
  have hP_nd := negdef_bootstrap hp11_c hp12_c hp22_c hp11_d hp12_d hp22_d hnear0 hker_neg
  -- Relate inertia to I2d and conclude AntitoneOn
  let I2d : ℝ → ℝ := fun t => M * ∑ i : Fin 3, m i * (x i t ^ 2 + y i t ^ 2)
  have hinertia_eq : ∀ t ∈ Set.Ico 0 tc, inertia m q t = I2d t := by
    intro t ht
    have h01 := sep_sq_2d he₁ he₂ he₁₂ (hrep t ht 0) (hrep t ht 1)
    have h12 := sep_sq_2d he₁ he₂ he₁₂ (hrep t ht 1) (hrep t ht 2)
    have h02 := sep_sq_2d he₁ he₂ he₁₂ (hrep t ht 0) (hrep t ht 2)
    have hx0 : ∑ i : Fin 3, m i * x i t = 0 := hcm1.2 t ht
    have hy0 : ∑ i : Fin 3, m i * y i t = 0 := hcm2.2 t ht
    simp only [inertia, separation, I2d]
    rw [h01, h12, h02]
    change m 0 * m 1 * ((x 1 t - x 0 t) ^ 2 + (y 1 t - y 0 t) ^ 2) +
        m 1 * m 2 * ((x 2 t - x 1 t) ^ 2 + (y 2 t - y 1 t) ^ 2) +
        m 0 * m 2 * ((x 2 t - x 0 t) ^ 2 + (y 2 t - y 0 t) ^ 2) =
      M * ∑ i : Fin 3, m i * (x i t ^ 2 + y i t ^ 2)
    rw [Fin.sum_univ_three] at hx0 hy0
    dsimp only [M]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    linear_combination
      -(m 0 * x 0 t + m 1 * x 1 t + m 2 * x 2 t) * hx0 -
      (m 0 * y 0 t + m 1 * y 1 t + m 2 * y 2 t) * hy0
  have hI2d_cont : ContinuousOn I2d (Set.Ioo 0 tc) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul ((((projPos_continuousOn hq cm₀ e₁ i).mono Set.Ioo_subset_Ico_self).pow 2).add
        (((projPos_continuousOn hq cm₀ e₂ i).mono Set.Ioo_subset_Ico_self).pow 2)))
  have hI2d_deriv : ∀ t ∈ Set.Ioo 0 tc, HasDerivAt I2d (2 * M * (p11 t + p22 t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => ∑ i : Fin 3, m i * (x i s ^ 2 + y i s ^ 2))
        (∑ i : Fin 3, m i * (2 * x i t * vx i t + 2 * y i t * vy i t)) t := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hx := (projPos_hasDerivAt hq cm₀ e₁ i ht).fun_pow 2
      have hy := (projPos_hasDerivAt hq cm₀ e₂ i ht).fun_pow 2
      exact hasDerivAt_congr_deriv ((hx.fun_add hy).const_mul (m i)) (by ring)
    refine hasDerivAt_congr_deriv (h1.const_mul M) ?_
    simp only [p11, p22, Fin.sum_univ_three]; ring
  have hI2d_anti : AntitoneOn I2d (Set.Ioo 0 tc) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 tc) hI2d_cont ?_ ?_
    · rw [interior_Ioo]
      exact fun t ht => (hI2d_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hI2d_deriv t ht).deriv]
      have htr := (hP_nd t ht).1
      nlinarith
  intro s hs t ht hst
  rw [hinertia_eq s (Set.Ioo_subset_Ico_self hs), hinertia_eq t (Set.Ioo_subset_Ico_self ht)]
  exact hI2d_anti hs ht hst

-- ============================================================================
-- Section 6: Question 2 (Preservation of Strict Side-Length Ordering)
-- ============================================================================

set_option maxHeartbeats 400000 in
lemma equal_mass_dist_lt_preserved {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (heq : ∀ i j, m i = m j) {q : Positions} {tc : ℝ} (hq : StartsFromRest m q tc)
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hinit : separation q b c 0 < separation q a c 0) :
    ∀ t ∈ Set.Ico 0 tc, separation q b c t < separation q a c t := by
  let mv : ℝ := m 0
  have hmv_pos : 0 < mv := hm 0
  have hm_val : ∀ i : Fin 3, m i = mv := fun i => heq i 0
  let M : ℝ := ∑ i : Fin 3, m i
  let cm₀ : Space := M⁻¹ • ∑ i : Fin 3, m i • q i 0
  obtain ⟨e₁, e₂, he₁, he₂, he₁₂, hrep⟩ := exists_planar_frame hm hq
  let x : Fin 3 → ℝ → ℝ := projPos q cm₀ e₁
  let y : Fin 3 → ℝ → ℝ := projPos q cm₀ e₂
  let vx : Fin 3 → ℝ → ℝ := projVel q tc e₁
  let vy : Fin 3 → ℝ → ℝ := projVel q tc e₂
  let u1 : ℝ → ℝ := fun t => x b t - x a t
  let u2 : ℝ → ℝ := fun t => y b t - y a t
  let v1 : ℝ → ℝ := fun t => x c t - (x a t + x b t) / 2
  let v2 : ℝ → ℝ := fun t => y c t - (y a t + y b t) / 2
  let du1 : ℝ → ℝ := fun t => vx b t - vx a t
  let du2 : ℝ → ℝ := fun t => vy b t - vy a t
  let dv1 : ℝ → ℝ := fun t => vx c t - (vx a t + vx b t) / 2
  let dv2 : ℝ → ℝ := fun t => vy c t - (vy a t + vy b t) / 2
  let D0 : ℝ → ℝ := fun t => u1 t * v2 t - u2 t * v1 t
  have hD0_ne : ∀ t ∈ Set.Ico 0 tc, D0 t ≠ 0 := by
    intro t ht
    have hcr := cross_2d_ne_zero (affine_indep_2d hq ht (hrep t ht)) hab hac hbc
    have heqD : D0 t = (x b t - x a t) * (y c t - y a t) - (y b t - y a t) * (x c t - x a t) := by
      dsimp [D0, u1, u2, v1, v2]; ring
    rwa [heqD]
  let s : ℝ := if 0 < D0 0 then 1 else -1
  let Delta : ℝ → ℝ := fun t => s * D0 t
  have hu1_cont : ContinuousOn u1 (Set.Ico 0 tc) :=
    (projPos_continuousOn hq cm₀ e₁ b).sub (projPos_continuousOn hq cm₀ e₁ a)
  have hu2_cont : ContinuousOn u2 (Set.Ico 0 tc) :=
    (projPos_continuousOn hq cm₀ e₂ b).sub (projPos_continuousOn hq cm₀ e₂ a)
  have hv1_cont : ContinuousOn v1 (Set.Ico 0 tc) :=
    (projPos_continuousOn hq cm₀ e₁ c).sub
      (((projPos_continuousOn hq cm₀ e₁ a).add (projPos_continuousOn hq cm₀ e₁ b)).div_const 2)
  have hv2_cont : ContinuousOn v2 (Set.Ico 0 tc) :=
    (projPos_continuousOn hq cm₀ e₂ c).sub
      (((projPos_continuousOn hq cm₀ e₂ a).add (projPos_continuousOn hq cm₀ e₂ b)).div_const 2)
  have hdu1_cont : ContinuousOn du1 (Set.Ico 0 tc) :=
    (projVel_continuousOn hq e₁ b).sub (projVel_continuousOn hq e₁ a)
  have hdu2_cont : ContinuousOn du2 (Set.Ico 0 tc) :=
    (projVel_continuousOn hq e₂ b).sub (projVel_continuousOn hq e₂ a)
  have hdv1_cont : ContinuousOn dv1 (Set.Ico 0 tc) :=
    (projVel_continuousOn hq e₁ c).sub
      (((projVel_continuousOn hq e₁ a).add (projVel_continuousOn hq e₁ b)).div_const 2)
  have hdv2_cont : ContinuousOn dv2 (Set.Ico 0 tc) :=
    (projVel_continuousOn hq e₂ c).sub
      (((projVel_continuousOn hq e₂ a).add (projVel_continuousOn hq e₂ b)).div_const 2)
  have hDelta_cont : ContinuousOn Delta (Set.Ico 0 tc) :=
    continuousOn_const.mul ((hu1_cont.mul hv2_cont).sub (hu2_cont.mul hv1_cont))
  have hDelta_pos : ∀ t ∈ Set.Ico 0 tc, 0 < Delta t := by
    refine pos_on_Ico_of_ne_zero hDelta_cont ?_ ?_
    · dsimp [Delta, s]
      split_ifs with h
      · linarith
      · have hne := hD0_ne 0 ⟨le_rfl, hq.1⟩
        push Not at h
        linarith [lt_of_le_of_ne h hne]
    · intro t ht
      have hs_ne : s ≠ 0 := by dsimp [s]; split_ifs <;> norm_num
      exact mul_ne_zero hs_ne (hD0_ne t ht)
  let dotuv : ℝ → ℝ := fun t => u1 t * v1 t + u2 t * v2 t
  have hdot_eq : ∀ t ∈ Set.Ico 0 tc, separation q a c t ^ 2 - separation q b c t ^ 2 = 2 * dotuv t := by
    intro t ht
    have hac2 := sep_sq_2d he₁ he₂ he₁₂ (hrep t ht a) (hrep t ht c)
    have hbc2 := sep_sq_2d he₁ he₂ he₁₂ (hrep t ht b) (hrep t ht c)
    simp only [separation, dotuv, u1, u2, v1, v2] at hac2 hbc2 ⊢
    rw [hac2, hbc2]
    ring
  have hdot_iff : ∀ t ∈ Set.Ico 0 tc, separation q b c t < separation q a c t ↔ 0 < dotuv t := by
    intro t ht
    have hnn_bc : 0 ≤ separation q b c t := dist_nonneg
    have hnn_ac : 0 ≤ separation q a c t := dist_nonneg
    constructor
    · intro hlt
      have hsq : separation q b c t ^ 2 < separation q a c t ^ 2 := by nlinarith
      linarith [hdot_eq t ht]
    · intro hpos
      have hsq : separation q b c t ^ 2 < separation q a c t ^ 2 := by linarith [hdot_eq t ht]
      nlinarith
  have hdot0 : 0 < dotuv 0 := (hdot_iff 0 ⟨le_rfl, hq.1⟩).mp hinit
  have hdot_cont : ContinuousOn dotuv (Set.Ico 0 tc) :=
    (hu1_cont.mul hv1_cont).add (hu2_cont.mul hv2_cont)
  let Lu : ℝ → ℝ := fun t => s * (u1 t * du2 t - u2 t * du1 t)
  let Lv : ℝ → ℝ := fun t => s * (v1 t * dv2 t - v2 t * dv1 t)
  have hLu_cont : ContinuousOn Lu (Set.Ico 0 tc) :=
    continuousOn_const.mul ((hu1_cont.mul hdu2_cont).sub (hu2_cont.mul hdu1_cont))
  have hLv_cont : ContinuousOn Lv (Set.Ico 0 tc) :=
    continuousOn_const.mul ((hv1_cont.mul hdv2_cont).sub (hv2_cont.mul hdv1_cont))
  have hLu0 : Lu 0 = 0 := by simp [Lu, du1, du2, vx, vy, projVel_zero hq]
  have hLv0 : Lv 0 = 0 := by simp [Lv, dv1, dv2, vx, vy, projVel_zero hq]
  have herase_a : Finset.univ.erase a = {b, c} := fin3_erase_eq hab hac hbc
  have herase_b : Finset.univ.erase b = {a, c} := fin3_erase_eq hab.symm hbc hac
  have herase_c : Finset.univ.erase c = {a, b} := fin3_erase_eq hac.symm hbc.symm hab
  have hLu_deriv : ∀ t ∈ Set.Ioo 0 tc,
      HasDerivAt Lu (mv * Delta t * (1 / separation q b c t ^ 3 - 1 / separation q a c t ^ 3)) t := by
    intro t ht
    have hu1' : HasDerivAt u1 (du1 t) t :=
      (projPos_hasDerivAt hq cm₀ e₁ b ht).fun_sub (projPos_hasDerivAt hq cm₀ e₁ a ht)
    have hu2' : HasDerivAt u2 (du2 t) t :=
      (projPos_hasDerivAt hq cm₀ e₂ b ht).fun_sub (projPos_hasDerivAt hq cm₀ e₂ a ht)
    have hdu1' : HasDerivAt du1
        ((∑ j ∈ Finset.univ.erase b, (m j / separation q b j t ^ 3) * (x j t - x b t)) -
         (∑ j ∈ Finset.univ.erase a, (m j / separation q a j t ^ 3) * (x j t - x a t))) t :=
      (projVel_hasDerivAt hq cm₀ e₁ b ht).fun_sub (projVel_hasDerivAt hq cm₀ e₁ a ht)
    have hdu2' : HasDerivAt du2
        ((∑ j ∈ Finset.univ.erase b, (m j / separation q b j t ^ 3) * (y j t - y b t)) -
         (∑ j ∈ Finset.univ.erase a, (m j / separation q a j t ^ 3) * (y j t - y a t))) t :=
      (projVel_hasDerivAt hq cm₀ e₂ b ht).fun_sub (projVel_hasDerivAt hq cm₀ e₂ a ht)
    have h1 := ((hu1'.fun_mul hdu2').fun_sub (hu2'.fun_mul hdu1')).const_mul s
    refine hasDerivAt_congr_deriv h1 ?_
    simp only [herase_a, herase_b, Finset.sum_pair hbc, Finset.sum_pair hac,
      hm_val, Delta, D0, u1, u2, v1, v2, separation_symm q b a t]
    ring
  have hLv_deriv : ∀ t ∈ Set.Ioo 0 tc,
      HasDerivAt Lv (-(3 / 4) * (mv * Delta t * (1 / separation q b c t ^ 3 - 1 / separation q a c t ^ 3))) t := by
    intro t ht
    have hv1' : HasDerivAt v1 (dv1 t) t :=
      (projPos_hasDerivAt hq cm₀ e₁ c ht).fun_sub
        (((projPos_hasDerivAt hq cm₀ e₁ a ht).fun_add (projPos_hasDerivAt hq cm₀ e₁ b ht)).div_const 2)
    have hv2' : HasDerivAt v2 (dv2 t) t :=
      (projPos_hasDerivAt hq cm₀ e₂ c ht).fun_sub
        (((projPos_hasDerivAt hq cm₀ e₂ a ht).fun_add (projPos_hasDerivAt hq cm₀ e₂ b ht)).div_const 2)
    have hdv1' : HasDerivAt dv1
        ((∑ j ∈ Finset.univ.erase c, (m j / separation q c j t ^ 3) * (x j t - x c t)) -
         ((∑ j ∈ Finset.univ.erase a, (m j / separation q a j t ^ 3) * (x j t - x a t)) +
          (∑ j ∈ Finset.univ.erase b, (m j / separation q b j t ^ 3) * (x j t - x b t))) / 2) t :=
      (projVel_hasDerivAt hq cm₀ e₁ c ht).fun_sub
        (((projVel_hasDerivAt hq cm₀ e₁ a ht).fun_add (projVel_hasDerivAt hq cm₀ e₁ b ht)).div_const 2)
    have hdv2' : HasDerivAt dv2
        ((∑ j ∈ Finset.univ.erase c, (m j / separation q c j t ^ 3) * (y j t - y c t)) -
         ((∑ j ∈ Finset.univ.erase a, (m j / separation q a j t ^ 3) * (y j t - y a t)) +
          (∑ j ∈ Finset.univ.erase b, (m j / separation q b j t ^ 3) * (y j t - y b t))) / 2) t :=
      (projVel_hasDerivAt hq cm₀ e₂ c ht).fun_sub
        (((projVel_hasDerivAt hq cm₀ e₂ a ht).fun_add (projVel_hasDerivAt hq cm₀ e₂ b ht)).div_const 2)
    have h1 := ((hv1'.fun_mul hdv2').fun_sub (hv2'.fun_mul hdv1')).const_mul s
    refine hasDerivAt_congr_deriv h1 ?_
    simp only [herase_a, herase_b, herase_c, Finset.sum_pair hbc, Finset.sum_pair hac,
      Finset.sum_pair hab, hm_val, Delta, D0, u1, u2, v1, v2,
      separation_symm q b a t, separation_symm q c a t, separation_symm q c b t]
    ring
  have hLv_eq : ∀ t ∈ Set.Ico 0 tc, Lv t = -(3 / 4) * Lu t := by
    have hcomb_cont : ContinuousOn (fun t => Lv t + (3 / 4) * Lu t) (Set.Ico 0 tc) :=
      hLv_cont.add (continuousOn_const.mul hLu_cont)
    have hcomb_deriv : ∀ t ∈ Set.Ioo 0 tc, HasDerivAt (fun t => Lv t + (3 / 4) * Lu t) 0 t := by
      intro t ht
      have h1 := (hLv_deriv t ht).fun_add ((hLu_deriv t ht).const_mul (3 / 4))
      exact hasDerivAt_congr_deriv h1 (by ring)
    have hcomb0 : Lv 0 + (3 / 4) * Lu 0 = 0 := by simp [hLu0, hLv0]
    intro t ht
    have hconst := eq_const_of_deriv_eq_zero_Ico hcomb_cont hcomb_deriv t ht
    linarith
  let g : ℝ → ℝ := fun t => dotuv t / Delta t
  have hg_cont : ContinuousOn g (Set.Ico 0 tc) :=
    hdot_cont.div hDelta_cont (fun t ht => (hDelta_pos t ht).ne')
  have hg_deriv : ∀ t ∈ Set.Ioo 0 tc,
      HasDerivAt g (((v1 t ^ 2 + v2 t ^ 2 + (3 / 4) * (u1 t ^ 2 + u2 t ^ 2)) * Lu t) / Delta t ^ 2) t := by
    intro t ht
    have hu1' : HasDerivAt u1 (du1 t) t :=
      (projPos_hasDerivAt hq cm₀ e₁ b ht).fun_sub (projPos_hasDerivAt hq cm₀ e₁ a ht)
    have hu2' : HasDerivAt u2 (du2 t) t :=
      (projPos_hasDerivAt hq cm₀ e₂ b ht).fun_sub (projPos_hasDerivAt hq cm₀ e₂ a ht)
    have hv1' : HasDerivAt v1 (dv1 t) t :=
      (projPos_hasDerivAt hq cm₀ e₁ c ht).fun_sub
        (((projPos_hasDerivAt hq cm₀ e₁ a ht).fun_add (projPos_hasDerivAt hq cm₀ e₁ b ht)).div_const 2)
    have hv2' : HasDerivAt v2 (dv2 t) t :=
      (projPos_hasDerivAt hq cm₀ e₂ c ht).fun_sub
        (((projPos_hasDerivAt hq cm₀ e₂ a ht).fun_add (projPos_hasDerivAt hq cm₀ e₂ b ht)).div_const 2)
    have hdot' : HasDerivAt dotuv (du1 t * v1 t + u1 t * dv1 t + (du2 t * v2 t + u2 t * dv2 t)) t :=
      (hu1'.fun_mul hv1').fun_add (hu2'.fun_mul hv2')
    have hDelta' : HasDerivAt Delta
        (s * (du1 t * v2 t + u1 t * dv2 t - (du2 t * v1 t + u2 t * dv1 t))) t :=
      ((hu1'.fun_mul hv2').fun_sub (hu2'.fun_mul hv1')).const_mul s
    have hdiv := hdot'.fun_div hDelta' (hDelta_pos t (Set.Ioo_subset_Ico_self ht)).ne'
    refine hasDerivAt_congr_deriv hdiv ?_
    have hLv_t := hLv_eq t (Set.Ioo_subset_Ico_self ht)
    have hnum : (du1 t * v1 t + u1 t * dv1 t + (du2 t * v2 t + u2 t * dv2 t)) * Delta t -
        dotuv t * (s * (du1 t * v2 t + u1 t * dv2 t - (du2 t * v1 t + u2 t * dv1 t))) =
        (v1 t ^ 2 + v2 t ^ 2) * Lu t - (u1 t ^ 2 + u2 t ^ 2) * Lv t := by
      simp only [Delta, D0, dotuv, Lu, Lv]; ring
    rw [hnum, hLv_t]
    ring
  have hdot_pos : ∀ t ∈ Set.Ico 0 tc, 0 < dotuv t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁_mem, hdot_t₁, hdot_before⟩ :=
      exists_first_nonpos hdot_cont hdot0 hnot
    have hsub_cc : Set.Icc 0 t₁ ⊆ Set.Ico 0 tc :=
      fun s hs => ⟨hs.1, hs.2.trans_lt ht₁_mem.2⟩
    have hLu_mono : StrictMonoOn Lu (Set.Icc 0 t₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 t₁) (hLu_cont.mono hsub_cc) ?_
      intro t ht
      rw [interior_Icc] at ht
      have ht_oo : t ∈ Set.Ioo 0 tc := ⟨ht.1, ht.2.trans ht₁_mem.2⟩
      have ht_co : t ∈ Set.Ico 0 tc := Set.Ioo_subset_Ico_self ht_oo
      rw [(hLu_deriv t ht_oo).deriv]
      have hrbc_lt : separation q b c t < separation q a c t :=
        (hdot_iff t ht_co).mpr (hdot_before t ⟨ht.1.le, ht.2⟩)
      have hrbc_pos : 0 < separation q b c t := separation_pos hq ht_co hbc
      have hrac_pos : 0 < separation q a c t := separation_pos hq ht_co hac
      have hpow_lt : separation q b c t ^ 3 < separation q a c t ^ 3 :=
        pow_lt_pow_left₀ hrbc_lt hrbc_pos.le (by decide)
      have hdiff_pos : 0 < 1 / separation q b c t ^ 3 - 1 / separation q a c t ^ 3 := by
        rw [sub_pos, one_div_lt_one_div (pow_pos hrac_pos 3) (pow_pos hrbc_pos 3)]
        exact hpow_lt
      exact mul_pos (mul_pos hmv_pos (hDelta_pos t ht_co)) hdiff_pos
    have hg_mono : StrictMonoOn g (Set.Icc 0 t₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 t₁) (hg_cont.mono hsub_cc) ?_
      intro t ht
      rw [interior_Icc] at ht
      have ht_oo : t ∈ Set.Ioo 0 tc := ⟨ht.1, ht.2.trans ht₁_mem.2⟩
      have ht_co : t ∈ Set.Ico 0 tc := Set.Ioo_subset_Ico_self ht_oo
      rw [(hg_deriv t ht_oo).deriv]
      have hLu_pos : 0 < Lu t := by
        rw [← hLu0]
        exact hLu_mono ⟨le_rfl, ht₁_mem.1.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
      have hD_pos := hDelta_pos t ht_co
      have hu_pos : 0 < u1 t ^ 2 + u2 t ^ 2 := by
        by_contra hle
        push Not at hle
        have hu10 : u1 t = 0 := by
          have : u1 t ^ 2 = 0 := by linarith [sq_nonneg (u1 t), sq_nonneg (u2 t)]
          exact sq_eq_zero_iff.mp this
        have hu20 : u2 t = 0 := by
          have : u2 t ^ 2 = 0 := by linarith [sq_nonneg (u1 t), sq_nonneg (u2 t)]
          exact sq_eq_zero_iff.mp this
        have hD0_0 : Delta t = 0 := by simp [Delta, D0, hu10, hu20]
        linarith
      exact div_pos (mul_pos (by linarith [sq_nonneg (v1 t), sq_nonneg (v2 t), hu_pos]) hLu_pos)
        (sq_pos_of_pos hD_pos)
    have hg_lt : g 0 < g t₁ := hg_mono ⟨le_rfl, ht₁_mem.1.le⟩ ⟨ht₁_mem.1.le, le_rfl⟩ ht₁_mem.1
    have hg0_pos : 0 < g 0 := div_pos hdot0 (hDelta_pos 0 ⟨le_rfl, hq.1⟩)
    have hgt₁_zero : g t₁ = 0 := by simp [g, hdot_t₁]
    linarith
  intro t ht
  exact (hdot_iff t ht).mpr (hdot_pos t ht)

lemma question2 {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (heq : ∀ i j, m i = m j) {q : Positions} {tc : ℝ} (hq : StartsFromRest m q tc)
    (hord : OrderedSides q 0) :
    ∀ t ∈ Set.Ioo 0 tc, OrderedSides q t := by
  have h12_02 := equal_mass_dist_lt_preserved hm heq hq (a := 0) (b := 1) (c := 2)
    (by decide) (by decide) (by decide) hord.2.2
  have hinit_01_21 : separation q 0 1 0 < separation q 2 1 0 := by
    rw [separation_symm q 2 1 0]
    exact hord.2.1
  have h01_21 := equal_mass_dist_lt_preserved hm heq hq (a := 2) (b := 0) (c := 1)
    (by decide) (by decide) (by decide) hinit_01_21
  intro t ht
  have ht_co := Set.Ioo_subset_Ico_self ht
  refine ⟨separation_pos hq ht_co (by decide), ?_, h12_02 t ht_co⟩
  have h := h01_21 t ht_co
  rwa [separation_symm q 2 1 t] at h

end OMA.S_mo_13933.Proof

theorem OMA.solution : type_of% @OMA.S_mo_13933.main := by
  intro m q tc hm hq
  exact ⟨OMA.S_mo_13933.Proof.question1 hm hq,
    fun heq hord => OMA.S_mo_13933.Proof.question2 hm heq hq hord⟩
