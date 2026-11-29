import FormalConjectures.ErdosProblems.«1047»
import Mathlib.Analysis.Complex.OpenMapping

/-! Shorter proof of Goodman's quartic example (1966) for Erdős Problem 1047:
the strict sublevel set `‖(z^2 + 1)(z - 2)^2‖ < 5^(3/2)/4` is bounded, avoids the
barriers `Re z = 1/2` and `{Re z < 1/2, Im z = 0}`, has one component per root
`{-i, i, 2}`, and the component around `2` fails convexity between `0.51 ± 0.5i`. -/

open Polynomial Set

theorem OMA.solution : type_of% @Erdos1047.erdos_1047.variants.goodman := by
  classical
  let p : ℂ[X] := (X ^ 2 + 1) * (X - C 2) ^ 2
  let c : ℝ := (5 : ℝ) ^ ((3 : ℝ) / 2) / 4
  let S : Set ℂ := Erdos1047.strictSublevelSet p c
  let q (x y : ℝ) : ℝ := (x ^ 2 + (y - 1) ^ 2) * (x ^ 2 + (y + 1) ^ 2) * ((x - 2) ^ 2 + y ^ 2) ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hc2 : c ^ 2 = 125 / 16 := by
    dsimp [c]
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hp (z : ℂ) : p.eval z = (z - Complex.I) * (z + Complex.I) * (z - 2) ^ 2 := by
    simp only [p, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_one, eval_C]
    have : (z - Complex.I) * (z + Complex.I) = z ^ 2 + 1 := by
      linear_combination -Complex.I_sq
    rw [this]
  have hS (z : ℂ) : z ∈ S ↔ q z.re z.im < 125 / 16 := by
    change ‖p.eval z‖ < c ↔ _
    rw [← sq_lt_sq₀ (norm_nonneg _) hc.le, hc2, hp, norm_mul, norm_mul, norm_pow]
    have hq : (‖z - Complex.I‖ * ‖z + Complex.I‖ * ‖z - 2‖ ^ 2) ^ 2 = q z.re z.im := by
      calc _ = ‖z - Complex.I‖ ^ 2 * ‖z + Complex.I‖ ^ 2 * (‖z - 2‖ ^ 2) ^ 2 := by ring
        _ = _ := by simp [Complex.sq_norm, Complex.normSq_apply, q]; ring
    rw [hq]
  have hbdd : Bornology.IsBounded S := by
    refine Metric.isBounded_ball.subset (t := Metric.ball 0 4) fun z hz => ?_
    rw [Metric.mem_ball, dist_zero_right]; by_contra! h
    have hi := norm_add_le (z - Complex.I) Complex.I
    rw [sub_add_cancel, Complex.norm_I] at hi
    have hj := norm_sub_le (z + Complex.I) Complex.I
    rw [add_sub_cancel_right, Complex.norm_I] at hj
    have hk := norm_add_le (z - 2) (2 : ℂ)
    rw [sub_add_cancel, Complex.norm_ofNat] at hk
    have h4 : 4 ≤ ‖p.eval z‖ := by
      rw [hp, norm_mul, norm_mul, norm_pow]
      have h12 : 1 ≤ ‖z - Complex.I‖ * ‖z + Complex.I‖ :=
        one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
      nlinarith [sq_nonneg (‖z - (2 : ℂ)‖ - 2)]
    have hlt4 : c < 4 := by nlinarith [hc2, hc]
    exact absurd ((show ‖p.eval z‖ < c from hz).trans hlt4) (not_lt_of_ge h4)
  have hopen : IsOpenMap p.eval := by
    have han : AnalyticOnNhd ℂ p.eval univ := fun v _ => p.differentiable.analyticAt v
    rcases han.is_constant_or_isOpenMap with ⟨w, hw⟩ | h
    · have : p.eval 0 = p.eval 2 := (hw 0).trans (hw 2).symm
      simp [hp] at this
    · exact h
  have hroot {z : ℂ} (hz : z ∈ S) : ∃ r ∈ connectedComponentIn S z, p.eval r = 0 := by
    let U := connectedComponentIn S z
    have hUS : U ⊆ S := connectedComponentIn_subset S z
    have hU : IsConnected U := isConnected_connectedComponentIn_iff.mpr hz
    have hSopen : IsOpen S := isOpen_lt p.continuous.norm continuous_const
    have hpre : IsPreconnected (closure U ∩ S) :=
      hU.isPreconnected.subset_closure (fun v hv => ⟨subset_closure hv, hUS hv⟩) inter_subset_left
    have hpart : closure U ∩ S ⊆ U :=
      hpre.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hz), hz⟩ inter_subset_right
    have hcl : closure (p.eval '' U) ⊆ p.eval '' closure U :=
      closure_minimal (image_mono subset_closure)
        (((hbdd.subset hUS).isCompact_closure).image p.continuous).isClosed
    exact (convex_ball (0 : ℂ) c).isPreconnected.subset_of_closure_inter_subset
      (hopen _ hSopen.connectedComponentIn)
      ⟨p.eval z, by simpa [S, Erdos1047.strictSublevelSet, Metric.mem_ball] using hz,
        ⟨z, mem_connectedComponentIn hz, rfl⟩⟩
      (fun w hw => by
        obtain ⟨v, hv, rfl⟩ := hcl hw.1
        exact ⟨v, hpart ⟨hv, by simpa [S, Erdos1047.strictSublevelSet, Metric.mem_ball] using hw.2⟩, rfl⟩)
      (Metric.mem_ball_self hc)
  have hbar {z : ℂ} (hz : z ∈ S) : z.re ≠ 1 / 2 ∧ (z.re < 1 / 2 → z.im ≠ 0) := by
    rw [hS] at hz
    refine ⟨fun hx => ?_, fun hx hy => ?_⟩
    · rw [hx] at hz
      have : q (1 / 2) z.im =
          125 / 16 + (z.im ^ 2 - 1 / 4) ^ 2 * (z.im ^ 4 + 7 / 2 * z.im ^ 2 + 25 / 16) := by
        dsimp [q]; ring
      nlinarith [sq_nonneg (z.im ^ 2 - 1 / 4), sq_nonneg (z.im ^ 2)]
    · rw [hy] at hz
      set t := 1 / 2 - z.re
      have ht : 0 ≤ t := sub_nonneg.mpr hx.le
      have : q z.re 0 = (45 / 16 + 3 / 2 * t + 1 / 2 * t ^ 2 + 2 * t ^ 3 + t ^ 4) ^ 2 := by
        dsimp [q, t]; ring
      have : 45 / 16 ≤ 45 / 16 + 3 / 2 * t + 1 / 2 * t ^ 2 + 2 * t ^ 3 + t ^ 4 := by
        linarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
      nlinarith
  let Z (z : ℂ) : Fin 3 := if z.re < 1 / 2 then if z.im < 0 then 0 else 1 else 2
  have hZ {z w : ℂ} (hz : z ∈ S) (hw : w ∈ connectedComponentIn S z) : Z z = Z w := by
    have hU := (isConnected_connectedComponentIn_iff.mpr hz).isPreconnected
    have hsub := connectedComponentIn_subset S z
    have hre := Complex.continuous_re.continuousOn (s := connectedComponentIn S z)
    have hne : ∀ v ∈ connectedComponentIn S z, v.re ≠ 1 / 2 := fun v hv => (hbar (hsub hv)).1
    have hl : z.re < 1 / 2 ↔ w.re < 1 / 2 :=
      ⟨fun h => hU.gt_of_ne hre hne ⟨z, mem_connectedComponentIn hz, h⟩ hw,
        fun h => hU.gt_of_ne hre hne ⟨w, hw, h⟩ (mem_connectedComponentIn hz)⟩
    by_cases hleft : z.re < 1 / 2
    · have him := Complex.continuous_im.continuousOn (s := connectedComponentIn S z)
      have hneIm : ∀ v ∈ connectedComponentIn S z, v.im ≠ 0 := fun v hv =>
        (hbar (hsub hv)).2 (hU.gt_of_ne hre hne ⟨z, mem_connectedComponentIn hz, hleft⟩ hv)
      have hi : z.im < 0 ↔ w.im < 0 :=
        ⟨fun h => hU.gt_of_ne him hneIm ⟨z, mem_connectedComponentIn hz, h⟩ hw,
          fun h => hU.gt_of_ne him hneIm ⟨w, hw, h⟩ (mem_connectedComponentIn hz)⟩
      simp only [Z, if_pos hleft, if_pos (hl.mp hleft), hi]
    · simp only [Z, if_neg hleft, if_neg (mt hl.mpr hleft)]
  let R : Fin 3 → ℂ := ![-Complex.I, Complex.I, 2]
  have hRm (i : Fin 3) : R i ∈ S := by
    change ‖p.eval (R i)‖ < c
    fin_cases i <;> simpa [R, hp] using hc
  have hRZ (i : Fin 3) : Z (R i) = i := by
    fin_cases i <;> apply Fin.ext <;> norm_num [R, Z, show (2 : ℂ).re = 2 from rfl]
  have hRe {r : ℂ} (hr : p.eval r = 0) : ∃ i, R i = r := by
    rw [hp] at hr
    simp only [mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), sub_eq_zero,
      add_eq_zero_iff_eq_neg] at hr
    rcases hr with (rfl | rfl) | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  let F (i : Fin 3) := connectedComponentIn S (R i)
  have hcomp {z : ℂ} (hz : z ∈ S) : ∃ i, connectedComponentIn S z = F i := by
    obtain ⟨r, hr, h0⟩ := hroot hz
    obtain ⟨i, rfl⟩ := hRe h0
    exact ⟨i, connectedComponentIn_eq hr⟩
  have heq : Erdos1047.componentsIn S = range F := by
    ext t
    exact ⟨fun ⟨z, hz, ht⟩ => (hcomp hz).imp fun i hi => hi.symm.trans ht.symm,
      fun ⟨i, hi⟩ => ⟨R i, hRm i, hi.symm⟩⟩
  have hinj : Function.Injective F := fun i j hij => by
    have hj : R j ∈ F i := hij ▸ (mem_connectedComponentIn (hRm j) : R j ∈ F j)
    simpa [hRZ] using hZ (hRm i) hj
  refine ⟨by rw [heq, Set.ncard_range_of_injective hinj]; simp, F 2,
    by rw [heq]; exact ⟨2, rfl⟩, fun hconv => ?_⟩
  have hright {w : ℂ} (hw : w ∈ S) (hZw : Z w = 2) : w ∈ F 2 := by
    obtain ⟨i, hi⟩ := hcomp hw
    have hwF : w ∈ F i := hi ▸ mem_connectedComponentIn hw
    have : i = 2 := by simpa [hRZ, hZw] using hZ (hRm i) hwF
    rwa [← this]
  let wL : ℂ := ⟨51 / 100, -1 / 2⟩
  let wU : ℂ := ⟨51 / 100, 1 / 2⟩
  have hL : wL ∈ F 2 := hright ((hS wL).mpr (by norm_num [wL, q])) (by norm_num [wL, Z])
  have hU : wU ∈ F 2 := hright ((hS wU).mpr (by norm_num [wU, q])) (by norm_num [wU, Z])
  have hmid := connectedComponentIn_subset S (R 2)
    (hconv hL hU (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num))
  have hmeq : (1 / 2 : ℝ) • wL + (1 / 2 : ℝ) • wU = (⟨51 / 100, 0⟩ : ℂ) := by
    apply Complex.ext <;> norm_num [wL, wU]
  rw [hmeq, hS] at hmid
  norm_num [q] at hmid
