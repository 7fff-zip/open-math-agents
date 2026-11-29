import OMAStatements.S_mo_386858
import Mathlib

open OMA.S_mo_386858 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_386858.main := by
  intro h
  obtain ⟨P, hPx⟩ : ∃ P : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ, ∀ x, P x = x 0 :=
    ⟨EuclideanSpace.proj (0 : Fin 1), fun _ => rfl⟩
  obtain ⟨e, he, hne, hx⟩ : ∃ e : EuclideanSpace ℝ (Fin 1),
      P e = 1 ∧ ‖e‖ = 1 ∧ ∀ x, x = P x • e := by
    refine ⟨EuclideanSpace.single 0 1, by simp [hPx], by simp, fun x => ?_⟩
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [hPx]
  have hf : ∀ x, HasFDerivAt (fun y (_ : Fin 1) => P y ^ 2)
      (ContinuousLinearMap.pi fun _ : Fin 1 => (2 * P x) • P) x := fun x =>
    hasFDerivAt_pi.2 fun _ => ((P.hasFDerivAt (x := x)).pow 2).congr_fderiv (by norm_num)
  have hD : ∀ x w j, fderiv ℝ (fun y (_ : Fin 1) => P y ^ 2) x w j = 2 * P x * P w :=
    fun x w j => congrFun (DFunLike.congr_fun (hf x).fderiv w) j
  obtain ⟨v, hvp, hvn, hvz⟩ : ∃ v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      (∀ x, 0 < P x → v x = -e) ∧ (∀ x, P x < 0 → v x = e) ∧ (∀ x, P x = 0 → v x = 0) :=
    ⟨fun x => if 0 < P x then -e else if P x < 0 then e else 0, fun x h => if_pos h,
      fun x h => by simp [h, not_lt.2 h.le], fun x h => by simp [h]⟩
  have hdesc : ∀ x, P x ≠ 0 → IsDescentDir (fun y (_ : Fin 1) => P y ^ 2) x (v x) := by
    intro x h0 j
    rw [hD]
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · rw [hvn x h1, he]
      linarith
    · rw [hvp x h1, map_neg, he]
      linarith
  have hC : ParetoCritical (fun y (_ : Fin 1) => P y ^ 2) = {0} := by
    ext x
    constructor
    · intro hc
      by_contra h0
      have hp : P x ≠ 0 := fun hp => h0 ((hx x).trans (by rw [hp, zero_smul]))
      exact hc ⟨v x, hdesc x hp⟩
    · rintro rfl ⟨w, hw⟩
      have := hw 0
      rw [hD, map_zero] at this
      simp at this
  have hvor : ∀ x, v x = 0 ∨ IsDescentDir (fun y (_ : Fin 1) => P y ^ 2) x (v x) := by
    intro x
    by_cases h0 : P x = 0
    · exact Or.inl (hvz x h0)
    · exact Or.inr (hdesc x h0)
  obtain ⟨U, hU, hCU, hT⟩ := h 1 1 (fun y (_ : Fin 1) => P y ^ 2) (fun _ => 1) v
    (fun x => (hf x).differentiableAt) (fun _ => one_pos) hvor
  have h0U : (0 : EuclideanSpace ℝ (Fin 1)) ∈ U := hCU (by rw [hC]; rfl)
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 h0U
  obtain ⟨ε, hε, hεr, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ ε < 1 := by
    refine ⟨min (r / 2) (1 / 2), lt_min (by linarith) (by norm_num), ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hnx : ‖ε • e‖ = ε := by
    rw [norm_smul, Real.norm_of_nonneg hε.le, hne, mul_one]
  have hPε : P (ε • e) = ε := by
    rw [map_smul, he, smul_eq_mul, mul_one]
  have hxU : ε • e ∈ U := hrU (by rw [Metric.mem_ball, dist_zero_right, hnx]; exact hεr)
  have h2 : (fun x => x + (1 : ℝ) • v x)^[2] (ε • e) = ε • e := by
    have h1 : P (ε • e + -e) < 0 := by
      rw [map_add, map_neg, hPε, he]
      linarith
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      one_smul]
    rw [hvp (ε • e) (by rw [hPε]; exact hε), hvn _ h1]
    abel
  have hm : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n)) tendsto_id
  have hconst : ∀ n : ℕ, Metric.infDist ((fun x => x + (1 : ℝ) • v x)^[2 * n] (ε • e))
      (ParetoCritical (fun y (_ : Fin 1) => P y ^ 2)) = ε := fun n => by
    rw [Function.iterate_mul, Function.iterate_fixed h2, hC, Metric.infDist_singleton,
      dist_zero_right, hnx]
  have hlim : Tendsto (fun _ : ℕ => ε) atTop (𝓝 0) :=
    ((hT (ε • e) hxU).comp hm).congr hconst
  exact hε.ne' (tendsto_nhds_unique tendsto_const_nhds hlim)
