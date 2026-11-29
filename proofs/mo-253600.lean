import OMAStatements.S_mo_253600
import Mathlib

namespace MO253600

open OMA.S_mo_253600

lemma block (a b : ℂ) (p q g : ℝ) (hp : p ^ 2 ≤ 1) (hq : q ^ 2 ≤ 1) (hpq : |p + q| ≤ 2 * g) :
    ‖(p : ℂ) * a + b‖ ^ 2 + ‖(q : ℂ) * b + a‖ ^ 2 ≤ (2 + 2 * g) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have e1 : ‖(p : ℂ) * a + b‖ ^ 2 = p ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * p * (a * (starRingEnd ℂ) b).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    simp [Complex.mul_re, Complex.mul_im]; ring
  have e2 : ‖(q : ℂ) * b + a‖ ^ 2 = q ^ 2 * ‖b‖ ^ 2 + ‖a‖ ^ 2 + 2 * q * (a * (starRingEnd ℂ) b).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    simp [Complex.mul_re, Complex.mul_im]; ring
  have hre : |(a * (starRingEnd ℂ) b).re| ≤ ‖a‖ * ‖b‖ := by
    calc |(a * (starRingEnd ℂ) b).re| ≤ ‖a * (starRingEnd ℂ) b‖ := Complex.abs_re_le_norm _
      _ = ‖a‖ * ‖b‖ := by simp
  have hab : 2 * (‖a‖ * ‖b‖) ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hmix : (p + q) * (a * (starRingEnd ℂ) b).re ≤ g * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    have h1 : (p + q) * (a * (starRingEnd ℂ) b).re ≤ |p + q| * |(a * (starRingEnd ℂ) b).re| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |p + q| * |(a * (starRingEnd ℂ) b).re| ≤ (2 * g) * (‖a‖ * ‖b‖) :=
      mul_le_mul hpq hre (abs_nonneg _) (le_trans (abs_nonneg _) hpq)
    nlinarith [le_trans (abs_nonneg _) hpq]
  rw [e1, e2]
  nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]

lemma pair_sum (P : ℤ → Prop) [DecidablePred P] (hP : ∀ n, P (n + 1) ↔ ¬ P n) (h : ℤ → ℝ)
    (hs : Summable h) :
    ∑' n, (if P n then h n + h (n + 1) else 0) = ∑' n, h n := by
  have s1 : Summable fun n => if P n then h n else 0 :=
    hs.indicator (s := {n | P n}) |>.congr (fun n => by simp [Set.indicator])
  have hs' : Summable fun n => h (n + 1) := (Equiv.addRight (1 : ℤ)).summable_iff.mpr hs
  have s2 : Summable fun n => if P n then h (n + 1) else 0 :=
    hs'.indicator (s := {n | P n}) |>.congr (fun n => by simp [Set.indicator])
  have s3 : Summable fun n => if ¬ P n then h n else 0 :=
    hs.indicator (s := {n | ¬ P n}) |>.congr (fun n => by simp [Set.indicator])
  have e1 : (fun n => if P n then h n + h (n + 1) else 0) =
      fun n => (if P n then h n else 0) + (if P n then h (n + 1) else 0) := by
    funext n; split_ifs <;> simp
  have e2 : ∑' n, (if P n then h (n + 1) else 0) = ∑' n, (if ¬ P n then h n else 0) := by
    have := (Equiv.addRight (1 : ℤ)).tsum_eq (fun m => if ¬ P m then h m else 0)
    rw [← this]
    congr 1; funext n
    simp only [Equiv.coe_addRight, hP n, not_not]
  rw [e1, s1.tsum_add s2, e2, ← s1.tsum_add s3]
  congr 1; funext n; split_ifs <;> simp

noncomputable def B (α : ℝ) (P : ℤ → Prop) [DecidablePred P] (u : ℤ → ℂ) (n : ℤ) : ℂ :=
  (Real.cos (2 * Real.pi * (n * α)) : ℂ) * u n + if P n then u (n + 1) else u (n - 1)

lemma sq_add_le (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have := norm_add_le x y
  nlinarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]

lemma B_pt (α : ℝ) (P : ℤ → Prop) [DecidablePred P] (u : ℤ → ℂ) (n : ℤ) :
    ‖B α P u n‖ ^ 2 ≤ 2 * ‖u n‖ ^ 2 + 2 * (‖u (n + 1)‖ ^ 2 + ‖u (n - 1)‖ ^ 2) := by
  unfold B
  refine le_trans (sq_add_le _ _) ?_
  have h1 : ‖(Real.cos (2 * Real.pi * (n * α)) : ℂ) * u n‖ ^ 2 ≤ ‖u n‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have := Real.cos_sq_le_one (2 * Real.pi * (n * α))
    nlinarith [sq_nonneg ‖u n‖]
  have h2 : ‖(if P n then u (n + 1) else u (n - 1))‖ ^ 2 ≤ ‖u (n + 1)‖ ^ 2 + ‖u (n - 1)‖ ^ 2 := by
    split_ifs <;> nlinarith [sq_nonneg ‖u (n + 1)‖, sq_nonneg ‖u (n - 1)‖]
  linarith

lemma shift_summable (f : ℤ → ℝ) (hf : Summable f) (k : ℤ) : Summable fun n => f (n + k) :=
  (Equiv.addRight k).summable_iff.mpr hf

lemma B_bound (α g : ℝ) (P : ℤ → Prop) [DecidablePred P] (hP : ∀ n, P (n + 1) ↔ ¬ P n)
    (hg : ∀ n : ℤ, |Real.cos (2 * Real.pi * (n * α)) + Real.cos (2 * Real.pi * ((n + 1 : ℤ) * α))|
      ≤ 2 * g)
    (u : ℤ → ℂ) (hu : Summable fun n => ‖u n‖ ^ 2) :
    Summable (fun n => ‖B α P u n‖ ^ 2) ∧
      ∑' n, ‖B α P u n‖ ^ 2 ≤ (2 + 2 * g) * ∑' n, ‖u n‖ ^ 2 := by
  have hu1 := shift_summable _ hu 1
  have hum := shift_summable _ hu (-1)
  simp only [← sub_eq_add_neg] at hum
  have hs : Summable (fun n => ‖B α P u n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => B_pt α P u n) ?_
    exact (hu.mul_left 2).add ((hu1.add hum).mul_left 2)
  refine ⟨hs, ?_⟩
  rw [← pair_sum P hP _ hs, ← pair_sum P hP _ hu, ← tsum_mul_left]
  have hsf : Summable fun n => if P n then ‖u n‖ ^ 2 + ‖u (n + 1)‖ ^ 2 else 0 := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hu.add hu1)
    · split_ifs <;> positivity
    · split_ifs
      · exact le_rfl
      · positivity
  have hsg : Summable fun n => if P n then ‖B α P u n‖ ^ 2 + ‖B α P u (n + 1)‖ ^ 2 else 0 := by
    have hs1 := shift_summable _ hs 1
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hs.add hs1)
    · split_ifs <;> positivity
    · split_ifs
      · exact le_rfl
      · positivity
  refine hsg.tsum_le_tsum (fun n => ?_) (hsf.mul_left _)
  by_cases hn : P n
  · have hn1 : ¬ P (n + 1) := fun h => (hP n).mp h hn
    simp only [hn, if_true]
    have e1 : B α P u n = (Real.cos (2 * Real.pi * (n * α)) : ℂ) * u n + u (n + 1) := by
      simp [B, hn]
    have e2 : B α P u (n + 1) =
        (Real.cos (2 * Real.pi * ((n + 1 : ℤ) * α)) : ℂ) * u (n + 1) + u n := by
      simp [B, hn1]
    rw [e1, e2]
    exact block _ _ _ _ g (Real.cos_sq_le_one _) (Real.cos_sq_le_one _) (hg n)
  · simp [hn]

lemma lp_sq (f : lp (fun _ : ℤ => ℂ) 2) : ‖f‖ ^ 2 = ∑' n, ‖f n‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  simpa [Real.rpow_two] using this

lemma lp_summable (f : lp (fun _ : ℤ => ℂ) 2) : Summable fun n => ‖f n‖ ^ 2 := by
  have := (lp.memℓp f).summable (p := 2) (by norm_num)
  simpa [Real.rpow_two] using this

lemma memℓp_of (f : ℤ → ℂ) (hf : Summable fun n => ‖f n‖ ^ 2) :
    Memℓp f 2 := by
  apply memℓp_gen
  simpa [Real.rpow_two] using hf

lemma lp_le (f : lp (fun _ : ℤ => ℂ) 2) (C : ℝ) (hC : 0 ≤ C)
    (h : ∑' n, ‖f n‖ ^ 2 ≤ C ^ 2) : ‖f‖ ≤ C := by
  apply lp.norm_le_of_tsum_le (p := 2) (by norm_num) hC
  simpa [Real.rpow_two] using h

lemma cos_pair (α : ℝ) (n : ℤ) :
    |Real.cos (2 * Real.pi * (n * α)) + Real.cos (2 * Real.pi * ((n + 1 : ℤ) * α))|
      ≤ 2 * |Real.cos (Real.pi * α)| := by
  rw [Real.cos_add_cos]
  have e : (2 * Real.pi * (n * α) - 2 * Real.pi * ((n + 1 : ℤ) * α)) / 2 = -(Real.pi * α) := by
    push_cast; ring
  rw [e, Real.cos_neg, abs_mul, abs_mul]
  have := Real.abs_cos_le_one ((2 * Real.pi * (n * α) + 2 * Real.pi * ((n + 1 : ℤ) * α)) / 2)
  have h0 := abs_nonneg (Real.cos (Real.pi * α))
  rw [abs_two]
  nlinarith

lemma cos_lt (α : ℝ) (hα : 0 < α ∧ α < 1) : |Real.cos (Real.pi * α)| < 1 := by
  have hs : 0 < Real.sin (Real.pi * α) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos Real.pi_pos hα.1
    · nlinarith [Real.pi_pos]
  have := Real.sin_sq_add_cos_sq (Real.pi * α)
  have h2 : Real.cos (Real.pi * α) ^ 2 < 1 := by nlinarith
  exact (sq_lt_one_iff_abs_lt_one _).mp h2

theorem solution' : type_of% @OMA.S_mo_253600.main := by
  intro α hα
  set g := |Real.cos (Real.pi * α)| with hgdef
  have hg1 : g < 1 := cos_lt α hα
  have hg0 : 0 ≤ g := abs_nonneg _
  set K := 2 + 2 * g with hK
  have hK0 : 0 ≤ K := by linarith
  refine ⟨2 * Real.sqrt K, ?_, ?_⟩
  · have : Real.sqrt K < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
    linarith
  intro u
  have hu := lp_summable u
  have mk : ∀ (P : ℤ → Prop) [DecidablePred P], (∀ n, P (n + 1) ↔ ¬ P n) →
      ∃ w : lp (fun _ : ℤ => ℂ) 2, ⇑w = B α P ⇑u ∧ ‖w‖ ≤ Real.sqrt K * ‖u‖ := by
    intro P _ hP
    obtain ⟨hs, hle⟩ := B_bound α g P hP (cos_pair α) (⇑u) hu
    refine ⟨⟨B α P ⇑u, memℓp_of _ hs⟩, rfl, ?_⟩
    apply lp_le _ _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hK0, lp_sq]
    exact hle
  obtain ⟨w1, hw1, hn1⟩ := mk (fun n => Even n) (fun n => Int.even_add_one)
  obtain ⟨w2, hw2, hn2⟩ := mk (fun n => ¬ Even n) (fun n => by simp)
  refine ⟨w1 + w2, ?_, ?_⟩
  · rw [lp.coeFn_add, hw1, hw2]
    funext n
    by_cases hn : Even n
    · simp [B, H, hn]; ring
    · simp [B, H, hn]; ring
  · calc ‖w1 + w2‖ ≤ ‖w1‖ + ‖w2‖ := norm_add_le _ _
      _ ≤ Real.sqrt K * ‖u‖ + Real.sqrt K * ‖u‖ := add_le_add hn1 hn2
      _ = 2 * Real.sqrt K * ‖u‖ := by ring

end MO253600

theorem OMA.solution : type_of% @OMA.S_mo_253600.main := MO253600.solution'
