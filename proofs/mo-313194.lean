import OMAStatements.S_mo_313194
import Mathlib

open OMA.S_mo_313194

namespace Proof_mo_313194

theorem main : ∀ k : ℝ, (∀ n (p : ℝ × ℝ),
    energy ((step k)^[n] p) ≤ (2*k^2)^n * energy p) ∧
    (1 < 2*k^2 → ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ Function.minimalPeriod (step k) (x,0) = 8) := by
  intro k
  constructor
  · have bound (p : ℝ × ℝ) : energy (step k p) ≤ 2*k^2*energy p := by
      dsimp [energy,step]
      nlinarith [Real.sin_sq_le_sq (x := k*(p.2+p.1)), Real.sin_sq_le_sq (x := k*(p.2-p.1))]
    intro n p
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      calc
        _ ≤ 2*k^2*energy ((step k)^[n] p) := bound _
        _ ≤ 2*k^2*((2*k^2)^n*energy p) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by ring
  · intro hk
    let g := fun x : ℝ => Real.sin (2*k*Real.sin (k*x)) - x
    have hd : HasDerivAt g (2*k^2-1) 0 := by
      have h := (((((hasDerivAt_id (0:ℝ)).const_mul k).sin).const_mul (2*k)).sin).sub
        (hasDerivAt_id (0:ℝ))
      simpa [g, id_def, Pi.sub_def, pow_two, mul_assoc] using h
    have hp := hd.tendsto_slope_zero_right.eventually (lt_mem_nhds (show 0 < 2*k^2-1 by linarith))
    have small : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t < 1 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
    obtain ⟨a,ha,hsmall,hpos⟩ := (Filter.Eventually.and
      (show ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t from self_mem_nhdsWithin)
      (small.and hp)).exists
    have hg0 : g 0 = 0 := by simp [g]
    simp only [zero_add, hg0, sub_zero, smul_eq_mul] at hpos
    have hga : 0 < g a := pos_of_mul_pos_right hpos (inv_nonneg.mpr ha.le)
    have hg1 : g 1 ≤ 0 := sub_nonpos.mpr (Real.sin_le_one _)
    obtain ⟨x,hx,hroot⟩ := intermediate_value_Icc' hsmall.le
      (show ContinuousOn g (Set.Icc a 1) by dsimp [g]; fun_prop)
      (show (0:ℝ) ∈ Set.Icc (g 1) (g a) from ⟨hg1,hga.le⟩)
    have hx0 := lt_of_lt_of_le ha hx.1
    have hsin : Real.sin (2*k*Real.sin (k*x)) = x := sub_eq_zero.mp hroot
    let s := Real.sin (k*x)
    have h1 : step k (x,0) = (s,-s) := by simp [step,s]
    have h2 : step k (s,-s) = (0,-x) := by
      simp [step, show -s-s = -(2*s) by ring, ← mul_assoc, s, mul_comm k 2, hsin]
    have h3 : step k (0,-x) = (-s,-s) := by simp [step,s]
    have h4 : step k (-s,-s) = (-x,0) := by
      simp [step, show -s + -s = -(2*s) by ring, ← mul_assoc, s, mul_comm k 2, hsin]
    have hn (p : ℝ × ℝ) : step k (-p) = -step k p := by
      apply Prod.ext
      · change Real.sin (k*(-p.2 + -p.1)) = -Real.sin (k*(p.2+p.1))
        rw [← Real.sin_neg]
        congr 1
        ring
      · change Real.sin (k*(-p.2 - -p.1)) = -Real.sin (k*(p.2-p.1))
        rw [← Real.sin_neg]
        congr 1
        ring
    have four : (step k)^[4] (x,0) = (-x,0) := by
      change step k (step k (step k (step k (x,0)))) = _
      rw [h1,h2,h3,h4]
    have comm : Function.Commute (step k) Neg.neg := hn
    have eight : Function.IsPeriodicPt (step k) 8 (x,0) := by
      change (step k)^[4+4] (x,0) = _
      rw [Function.iterate_add_apply, four, show ((-x,0) : ℝ × ℝ) = -(x,0) by simp]
      rw [comm.iterate_left 4, four]
      simp
    refine ⟨x,hx0,hx.2,?_⟩
    have hdvd := eight.minimalPeriod_dvd
    have hnot : ¬ Function.minimalPeriod (step k) (x,0) ∣ 4 := by
      intro h
      have e := (Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr h).eq
      rw [four] at e
      have := congrArg Prod.fst e
      dsimp at this
      linarith
    have bound := Nat.le_of_dvd (by decide : 0 < 8) hdvd
    generalize Function.minimalPeriod (step k) (x,0) = d at *
    interval_cases d <;> norm_num at *

end Proof_mo_313194

theorem OMA.solution : type_of% @OMA.S_mo_313194.main := Proof_mo_313194.main
