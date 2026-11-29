import OMAStatements.S_mo_134165
import Mathlib

open scoped ContDiff Topology

private theorem main :
    ∀ samples : Finset ℝ, ∃ f : ℝ → ℝ,
      ContDiff ℝ ∞ f ∧ Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) ∧
      (∀ x ∈ samples, f x = 0 ∧ HasDerivAt f 0 x) ∧
      ¬ LipschitzOnWith 1 f (Set.Icc 0 1) := by
  classical
  intro samples
  obtain ⟨c, hc, hcs⟩ :=
    (Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1)).exists_notMem_finset samples
  have hopen : IsOpen (Set.Ioo (0 : ℝ) 1 \ (↑samples : Set ℝ)) :=
    isOpen_Ioo.sdiff samples.finite_toSet.isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen c ⟨hc, hcs⟩
  let f : ℝ → ℝ := fun x => Real.smoothTransition (1 - ((x - c) / (r / 2)) ^ 2)
  have hfzero (x : ℝ) (hx : r / 2 ≤ dist x c) : f x = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have hdiv : 1 ≤ |x - c| / (r / 2) := by
      apply (le_div_iff₀ (by positivity : 0 < r / 2)).2
      simpa [Real.dist_eq] using hx
    have hsq : 1 ≤ (|x - c| / (r / 2)) ^ 2 := by nlinarith
    rw [← abs_of_pos (by positivity : 0 < r / 2), ← abs_div, sq_abs] at hsq
    linarith
  have hfar (x : ℝ) (hx : x ∉ Set.Ioo (0 : ℝ) 1 ∨ x ∈ samples) : r ≤ dist x c := by
    by_contra! h
    have hxc := hball (Metric.mem_ball.mpr h)
    exact hx.elim (fun hx => hx hxc.1) (fun hx => hxc.2 hx)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp (contDiff_const.sub
      (((contDiff_id.sub contDiff_const).div_const _).pow 2))
  · exact fun x _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro x hx
    have hd := hfar x (Or.inr hx)
    have he : f =ᶠ[𝓝 x] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
        (show r / 2 < dist x c by linarith)] with y hy
      exact hfzero y (le_of_lt hy)
    exact ⟨hfzero x (by linarith), (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he⟩
  · intro h
    have hf0 : f 0 = 0 := hfzero 0 (by
      have := hfar 0 (Or.inl (by simp))
      linarith)
    have hfc : f c = 1 := by simp [f, Real.smoothTransition.one]
    have he := h.dist_le_mul c (show c ∈ Set.Icc (0 : ℝ) 1 from ⟨hc.1.le, hc.2.le⟩)
      0
      (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    rw [hfc, hf0] at he
    exact (not_le.mpr hc.2) (by simpa [Real.dist_eq, abs_of_pos hc.1] using he)

theorem OMA.solution : type_of% @OMA.S_mo_134165.main := main
