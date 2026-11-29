import OMAStatements.S_arxiv_2312_05156
import Mathlib

open Finset Filter OMA.S_arxiv_2312_05156

private lemma tail {x : ℕ → ℝ} {b : ℝ} (h : ∀ N, (∑ i ∈ range (N + 1), ((x i) ^ 2 +
    (x (i + 1) - x i) ^ 2)) ≤ b) : ∃ T, ∀ i ≥ T, |x i| ≤ 1 / 4 := by
  have hs : Summable fun i => (x i) ^ 2 := summable_of_sum_range_le (fun _ => sq_nonneg _) fun n =>
    (sum_le_sum_of_subset_of_nonneg (range_mono n.le_succ) fun _ _ _ => sq_nonneg _).trans <|
      (sum_le_sum fun _ _ => le_add_of_nonneg_right (sq_nonneg _)).trans (h n)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hs.tendsto_atTop_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16))
  exact ⟨T, fun i hi => by nlinarith [hT i hi, sq_abs (x i), abs_nonneg (x i)]⟩

private lemma inter (x y : ℕ → ℝ) (T : ℕ) (hx : ∀ i ≥ T, |x i| ≤ 1 / 4)
    (hy : ∀ i ≥ T, |y i| ≤ 1 / 4) (h0 : |x (2 * T + 1)| ≤ |x 0|) :
    (∑ i ∈ range (2 * T + 1), |x (i + 1)| * |y (2 * T - i)|) ≤
      ((∑ i ∈ range (2 * T + 1), |x i|) + ∑ i ∈ range (2 * T + 1), |y i|) / 4 := by
  refine (sum_le_sum fun i _ => show |x (i + 1)| * |y (2 * T - i)| ≤
      (|x (i + 1)| + |y (2 * T - i)|) / 4 by
    by_cases hi : T ≤ i + 1
    · nlinarith [hx _ hi, abs_nonneg (x (i + 1)), abs_nonneg (y (2 * T - i))]
    · nlinarith [hy (2 * T - i) (by omega), abs_nonneg (x (i + 1)), abs_nonneg (y (2 * T - i))]).trans ?_
  have hr : (∑ i ∈ range (2 * T + 1), |y (2 * T - i)|) = ∑ i ∈ range (2 * T + 1), |y i| := by
    simpa using sum_range_reflect (fun i => |y i|) (2 * T + 1)
  rw [← sum_div, sum_add_distrib, hr]
  linarith [sum_range_succ' (fun i => |x i|) (2 * T + 1), sum_range_succ (fun i => |x i|) (2 * T + 1)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_05156.main := by
  rintro d A B C D ⟨γ, _, β, H⟩
  let K := stepResponse A B C D
  obtain ⟨x, hx, hbx⟩ := H 1 0
  obtain ⟨y, hy, hby⟩ := H (-1) 0
  obtain ⟨Tx, hTx⟩ := tail (x := x) (b := β 1) (by simpa using hbx)
  obtain ⟨Ty, hTy⟩ := tail (x := y) (b := β (-1)) (by simpa using hby)
  let T := max Tx Ty
  have sx : ∀ i ≥ T, |x i| ≤ 1 / 4 := fun i hi => hTx i ((le_max_left ..).trans hi)
  have sy : ∀ i ≥ T, |y i| ≤ 1 / 4 := fun i hi => hTy i ((le_max_right ..).trans hi)
  have ser (a : ℝ) (z : ℕ → ℝ) (hz : trajectory K a 0 z) :
      PowerSeries.mk (fun i => z (i + 1) - a) = K * magnitude z := by
    ext i; simp [hz.2 i]
  have comm : PowerSeries.mk (fun i => x (i + 1) - 1) * magnitude y =
      PowerSeries.mk (fun i => y (i + 1) - (-1)) * magnitude x := by
    rw [ser 1 x hx, ser (-1) y hy]; ring
  have coef := congrArg (PowerSeries.coeff (R := ℝ) (2 * T)) comm
  have rx : (∑ i ∈ range (2 * T + 1), |x (2 * T - i)|) = ∑ i ∈ range (2 * T + 1), |x i| := by
    simpa using sum_range_reflect (fun i => |x i|) (2 * T + 1)
  have ry : (∑ i ∈ range (2 * T + 1), |y (2 * T - i)|) = ∑ i ∈ range (2 * T + 1), |y i| := by
    simpa using sum_range_reflect (fun i => |y i|) (2 * T + 1)
  simp only [PowerSeries.coeff_mul, magnitude, PowerSeries.coeff_mk,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, sub_neg_eq_add, sub_mul, add_mul, one_mul,
    sum_sub_distrib, sum_add_distrib, rx, ry] at coef
  have ix := inter x y T sx sy (by rw [hx.1]; linarith [sx (2 * T + 1) (by omega), show |1| = (1 : ℝ) by norm_num])
  have iy := inter y x T sy sx (by rw [hy.1]; linarith [sy (2 * T + 1) (by omega), show |(-1 : ℝ)| = 1 by norm_num])
  have ub := sum_le_sum (s := range (2 * T + 1)) fun i _ =>
    mul_le_mul_of_nonneg_right (le_abs_self (x (i + 1))) (abs_nonneg (y (2 * T - i)))
  have lb := sum_le_sum (s := range (2 * T + 1)) fun i _ =>
    mul_le_mul_of_nonneg_right (neg_abs_le (y (i + 1))) (abs_nonneg (x (2 * T - i)))
  simp only [neg_mul, sum_neg_distrib] at lb
  have pos : 0 < ∑ i ∈ range (2 * T + 1), |x i| :=
    sum_pos' (fun _ _ => abs_nonneg _) ⟨0, by simp, by rw [hx.1]; norm_num⟩
  have nn : 0 ≤ ∑ i ∈ range (2 * T + 1), |y i| := sum_nonneg fun _ _ => abs_nonneg _
  linarith
