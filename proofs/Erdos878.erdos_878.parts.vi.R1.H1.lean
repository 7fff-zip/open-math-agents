import OMAReductions.R_Erdos878_erdos_878_parts_vi_R1

/-!
# Proof of Erdos878.erdos_878.parts.vi.R1.H1

`H` is a sum of nonnegative terms over `Ico 1 x`, hence nonnegative and monotone.
Given `H (2^k) ≤ C 2^k log log log k` for `k ≥ K`, take `x` large and `k = log₂ x + 1`,
so `x < 2^k ≤ 2x` and `k ≤ 2 log x + 1 ≤ (log x)^2`. The elementary fact
`0 < a ≤ b^2, b > 0 → log a ≤ 2 log b`, combined with `2t ≤ t^2` for `t ≥ 2`,
applied three times gives `log log log k ≤ 2 log log log log x` once
`log x ≥ 3`, `log log x ≥ 2`, `log log log x ≥ 2`. Hence
`H x ≤ H (2^k) ≤ 4 C x log log log log x` eventually.
-/

namespace OMAProof.Erdos878vi

open Filter Asymptotics

lemma H_nonneg (x : ℕ) : 0 ≤ Erdos878.H x := by
  unfold Erdos878.H
  exact Finset.sum_nonneg fun n _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma H_mono {x y : ℕ} (h : x ≤ y) : Erdos878.H x ≤ Erdos878.H y := by
  unfold Erdos878.H
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right h)
    fun n _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma log_le_two_log {a b : ℝ} (ha : 0 < a) (_hb : 0 < b) (h : a ≤ b ^ 2) :
    Real.log a ≤ 2 * Real.log b := by
  have := Real.log_le_log ha h
  rw [Real.log_pow] at this
  push_cast at this
  linarith

lemma log_le_sq_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ b ^ 2)
    (hl : 2 ≤ Real.log b) : Real.log a ≤ (Real.log b) ^ 2 := by
  have := log_le_two_log ha hb h
  nlinarith

lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

end OMAProof.Erdos878vi

open Filter Asymptotics OMAProof.Erdos878vi in
theorem OMA.solution : OMA.R_Erdos878_erdos_878_parts_vi_R1.H1 := by
  intro hdy
  obtain ⟨C, hC, hev⟩ := hdy
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  have t0 : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t1 : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp t0
  have t2 : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp t1
  have t3 : Tendsto (fun x : ℕ => Real.log (Real.log (Real.log (x : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp t2
  refine IsBigO.of_bound (4 * C) ?_
  filter_upwards [t1.eventually_ge_atTop 3, t2.eventually_ge_atTop 2,
    t3.eventually_ge_atTop 2, eventually_ge_atTop (2 ^ (max K 3))] with x h1 h2 h3 hx
  have hx0 : x ≠ 0 := by
    intro h; subst h; simp at hx
  set n := Nat.log 2 x with hn
  set k := n + 1 with hk
  have hxk : x < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) x
  have hnx : 2 ^ n ≤ x := Nat.pow_log_le_self 2 hx0
  have hKk : max K 3 ≤ k := by
    by_contra hc
    push Not at hc
    have : 2 ^ k ≤ 2 ^ (max K 3) := Nat.pow_le_pow_right (by norm_num) hc.le
    omega
  have hk3 : 3 ≤ k := le_trans (le_max_right _ _) hKk
  have hKk' : K ≤ k := le_trans (le_max_left _ _) hKk
  -- real-valued facts
  have hxpos : (0 : ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero hx0
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have h2k : ((2 : ℝ) ^ k) ≤ 2 * x := by
    have : 2 ^ k ≤ 2 * x := by rw [hk, pow_succ]; omega
    exact_mod_cast this
  have hnlog : (n : ℝ) * Real.log 2 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) (show ((2 : ℝ) ^ n) ≤ x by exact_mod_cast hnx)
    rwa [Real.log_pow] at this
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hkle : (k : ℝ) ≤ (Real.log x) ^ 2 := by
    have : (n : ℝ) ≤ 2 * Real.log x := by nlinarith
    have hkn : (k : ℝ) = n + 1 := by rw [hk]; push_cast; ring
    rw [hkn]; nlinarith
  -- iterate the logarithm comparison
  have hkpos : (0 : ℝ) < k := by linarith
  have hlogk : 1 < Real.log k :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hkR)
  have s1 : Real.log k ≤ (Real.log (Real.log x)) ^ 2 :=
    log_le_sq_log hkpos (by linarith) hkle h2
  have s2 : Real.log (Real.log k) ≤ (Real.log (Real.log (Real.log x))) ^ 2 :=
    log_le_sq_log (by linarith) (by linarith) s1 h3
  have hllk : 0 < Real.log (Real.log k) := Real.log_pos hlogk
  have s3 : Real.log (Real.log (Real.log k)) ≤
      2 * Real.log (Real.log (Real.log (Real.log x))) :=
    log_le_two_log hllk (by linarith) s2
  have hL4 : 0 ≤ Real.log (Real.log (Real.log (Real.log (x : ℝ)))) :=
    Real.log_nonneg (by linarith)
  -- main estimate
  have hA : Erdos878.H x ≤ C * (2 ^ k : ℝ) * Real.log (Real.log (Real.log (k : ℝ))) :=
    le_trans (H_mono hxk.le) (by exact_mod_cast hK k hKk')
  have hmain : Erdos878.H x ≤
      4 * C * ((x : ℝ) * Real.log (Real.log (Real.log (Real.log (x : ℝ))))) := by
    have hpos : 0 ≤ 4 * C * ((x : ℝ) * Real.log (Real.log (Real.log (Real.log (x : ℝ))))) := by
      positivity
    rcases le_or_gt (Real.log (Real.log (Real.log (k : ℝ)))) 0 with hneg | hposL
    · have : C * (2 ^ k : ℝ) * Real.log (Real.log (Real.log (k : ℝ))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      linarith
    · have e1 : C * (2 ^ k : ℝ) * Real.log (Real.log (Real.log (k : ℝ))) ≤
          C * (2 * x) * Real.log (Real.log (Real.log (k : ℝ))) := by
        gcongr
      have e2 : C * (2 * x) * Real.log (Real.log (Real.log (k : ℝ))) ≤
          C * (2 * x) * (2 * Real.log (Real.log (Real.log (Real.log (x : ℝ))))) := by
        gcongr
      nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (H_nonneg x)]
  exact le_trans hmain (by gcongr; exact le_abs_self _)
