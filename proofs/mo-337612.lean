import OMAStatements.S_mo_337612
import Mathlib

namespace Gemini3Mo337612

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main :
    ∀ (L : ℝ), 0 ≤ L → L ≤ 2 * Real.pi →
    ∀ (γ v : ℝ → Plane),
      ContinuousOn v (Set.Icc 0 L) →
      (∀ t ∈ Set.Icc 0 L, HasDerivWithinAt γ (v t) (Set.Icc 0 L) t ∧ ‖v t‖ = 1) →
      (∀ t ∈ Set.Icc 0 L, ∀ s ∈ Set.Icc 0 L, t < s → s < t + Real.pi →
        InnerProductGeometry.angle (v t) (v s) ≤ s - t) →
      2 * Real.sin (L / 2) ≤ dist (γ L) (γ 0) := by
  intro L hL0 hL2pi γ v _hvc hderiv hangle
  rcases eq_or_lt_of_le hL0 with rfl | hLpos
  · simp
  set m : ℝ := L / 2
  have hm0 : 0 < m := by positivity
  have hmL : m < L := by dsimp [m]; linarith
  have hm_mem : m ∈ Set.Icc 0 L := ⟨hm0.le, hmL.le⟩
  have hm_pi : m ≤ Real.pi := by dsimp [m]; linarith
  have hvm_norm : ‖v m‖ = 1 := (hderiv m hm_mem).2
  have hvm_ne : v m ≠ 0 := by
    intro h0
    simp [h0] at hvm_norm
  let h : ℝ → ℝ := fun t => inner ℝ (γ t) (v m) - Real.sin (t - m)
  have hγ_cont : ContinuousOn γ (Set.Icc 0 L) := fun t ht =>
    (hderiv t ht).1.continuousWithinAt
  have hh_cont : ContinuousOn h (Set.Icc 0 L) :=
    (hγ_cont.inner continuousOn_const).sub
      (Real.continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn
  have hh_hasDerivAt : ∀ t ∈ interior (Set.Icc 0 L),
      HasDerivAt h (inner ℝ (v t) (v m) - Real.cos (t - m)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht_mem : t ∈ Set.Icc 0 L := Set.Ioo_subset_Icc_self ht
    have hnhds : Set.Icc 0 L ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    have hγ_deriv : HasDerivAt γ (v t) t :=
      (hderiv t ht_mem).1.hasDerivAt hnhds
    have hinner_deriv : HasDerivAt (fun x => inner ℝ (γ x) (v m)) (inner ℝ (v t) (v m)) t := by
      simpa using HasDerivAt.inner ℝ hγ_deriv (hasDerivAt_const t (v m))
    have hsin_deriv : HasDerivAt (fun x => Real.sin (x - m)) (Real.cos (t - m)) t := by
      have h1 : HasDerivAt (fun x : ℝ => x - m) 1 t := (hasDerivAt_id t).sub_const m
      have h2 := (Real.hasDerivAt_sin (t - m)).comp t h1
      rw [mul_one] at h2
      exact h2
    exact hinner_deriv.sub hsin_deriv
  have hderiv_nonneg : ∀ t ∈ interior (Set.Icc 0 L), 0 ≤ deriv h t := by
    intro t ht
    rw [(hh_hasDerivAt t ht).deriv]
    rw [interior_Icc] at ht
    have ht_mem : t ∈ Set.Icc 0 L := Set.Ioo_subset_Icc_self ht
    have hvt_norm : ‖v t‖ = 1 := (hderiv t ht_mem).2
    have hinner_cos : inner ℝ (v t) (v m) = Real.cos (InnerProductGeometry.angle (v t) (v m)) := by
      have hc := InnerProductGeometry.cos_angle (v t) (v m)
      rw [hvt_norm, hvm_norm, one_mul, div_one] at hc
      exact hc.symm
    have hangle_le : InnerProductGeometry.angle (v t) (v m) ≤ |t - m| := by
      rcases lt_trichotomy t m with htm | rfl | hmt
      · have hpi : m < t + Real.pi := by dsimp [m] at *; linarith [ht.1, hm_pi]
        rw [abs_of_neg (sub_neg.mpr htm), neg_sub]
        exact hangle t ht_mem m hm_mem htm hpi
      · rw [InnerProductGeometry.angle_self hvm_ne]
        exact abs_nonneg _
      · have hpi : t < m + Real.pi := by dsimp [m] at *; linarith [ht.2, hm_pi]
        rw [abs_of_pos (sub_pos.mpr hmt), InnerProductGeometry.angle_comm]
        exact hangle m hm_mem t ht_mem hmt hpi
    have habs_pi : |t - m| ≤ Real.pi := by
      rw [abs_le]
      dsimp [m] at *
      constructor <;> linarith [ht.1, ht.2, hm_pi]
    have hcos_le : Real.cos |t - m| ≤ Real.cos (InnerProductGeometry.angle (v t) (v m)) :=
      Real.antitoneOn_cos
        ⟨InnerProductGeometry.angle_nonneg (v t) (v m), InnerProductGeometry.angle_le_pi (v t) (v m)⟩
        ⟨abs_nonneg _, habs_pi⟩
        hangle_le
    rw [Real.cos_abs] at hcos_le
    linarith [hinner_cos, hcos_le]
  have hh_mono : MonotoneOn h (Set.Icc 0 L) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 L) hh_cont
      (fun t ht => (hh_hasDerivAt t ht).differentiableAt.differentiableWithinAt)
      hderiv_nonneg
  have hh_le : h 0 ≤ h L := hh_mono ⟨le_rfl, hL0⟩ ⟨hL0, le_rfl⟩ hL0
  have hsin_eq : Real.sin (L - m) - Real.sin (0 - m) = 2 * Real.sin (L / 2) := by
    have h1 : L - m = L / 2 := by dsimp [m]; ring
    have h2 : 0 - m = -(L / 2) := by dsimp [m]; ring
    rw [h1, h2, Real.sin_neg]
    ring
  have hinner_diff : 2 * Real.sin (L / 2) ≤ inner ℝ (γ L - γ 0) (v m) := by
    dsimp [h] at hh_le
    rw [inner_sub_left]
    linarith [hsin_eq]
  have hcs : inner ℝ (γ L - γ 0) (v m) ≤ dist (γ L) (γ 0) := by
    calc inner ℝ (γ L - γ 0) (v m)
        ≤ ‖γ L - γ 0‖ * ‖v m‖ := real_inner_le_norm _ _
      _ = dist (γ L) (γ 0) * 1 := by rw [dist_eq_norm, hvm_norm]
      _ = dist (γ L) (γ 0) := mul_one _
  exact hinner_diff.trans hcs

end Gemini3Mo337612

theorem OMA.solution : type_of% @OMA.S_mo_337612.main := Gemini3Mo337612.main
