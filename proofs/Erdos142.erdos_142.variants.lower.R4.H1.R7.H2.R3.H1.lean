import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R3
-- Credit: @Dolcruz

/-!
# Dyadic Geometric-Grid Interpolation for `Erdos142.r`

Proves `OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R3.H1`: given an eventual dyadic bound
`r k (2 ^ j) ≤ 2 ^ j / j ^ (1 + ε)` (`ε > 0`), monotonicity of `r k` on `N < 2 ^ (Nat.log 2 N + 1) ≤ 2 * N`
yields `r k N ≤ 2 * (log 2) ^ (1 + ε) * N / (log N) ^ (1 + ε)`, and absorbing the constant into
`(log N) ^ (ε / 2)` produces `r k N ≤ N / (log N) ^ (1 + ε / 2)` for all sufficiently large `N`.
-/

open Erdos142 Filter Real

private lemma r_bddAbove (k N : ℕ) :
    BddAbove {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 N), ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k),
      S.card = x} := by
  refine ⟨N, ?_⟩
  rintro n ⟨S, hS, _, rfl⟩
  have h := Finset.card_le_card hS
  rw [Nat.card_Icc] at h
  omega

private lemma r_mono (k : ℕ) {M N : ℕ} (hMN : M ≤ N) : r k M ≤ r k N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le_csSup' (r_bddAbove k N)
  rintro n ⟨S, hS, hfree, rfl⟩
  exact ⟨S, hS.trans (Finset.Icc_subset_Icc_right hMN), hfree, rfl⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R3.H1 := by
  intro k ε hε hdy
  obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.mp hdy
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let C : ℝ := 2 * (Real.log 2) ^ (1 + ε)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow := (tendsto_rpow_atTop (by positivity : 0 < ε / 2)).comp hlog
  filter_upwards [Filter.eventually_ge_atTop (max 2 (2 ^ J0)),
    hpow.eventually (Filter.eventually_ge_atTop C),
    hlog.eventually (Filter.eventually_gt_atTop 0)] with N hNge hC hlogN
  have hN2 : 2 ≤ N := (le_max_left 2 (2 ^ J0)).trans hNge
  have hNpow : 2 ^ J0 ≤ N := (le_max_right 2 (2 ^ J0)).trans hNge
  let j : ℕ := Nat.log 2 N + 1
  have hN_lt_2j : N < 2 ^ j := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have h2j_le : 2 ^ j ≤ 2 * N := by
    have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have h2 : 2 ^ j = 2 * 2 ^ Nat.log 2 N := by
      dsimp only [j]
      rw [pow_succ']
    omega
  have hj_ge : J0 ≤ j := by
    have hlog_ge : J0 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide : 1 < 2) hNpow
    omega
  have hj_pos : (0 : ℝ) < (j : ℝ) := by
    have : 0 < j := Nat.succ_pos _
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_le : Real.log (N : ℝ) ≤ (j : ℝ) * Real.log 2 := by
    have hle_real : (N : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hN_lt_2j.le
    calc
      Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ j) := Real.log_le_log hN_pos hle_real
      _ = (j : ℝ) * Real.log 2 := Real.log_pow 2 j
  have hdiv_le : Real.log (N : ℝ) / Real.log 2 ≤ (j : ℝ) :=
    (div_le_iff₀ hlog2_pos).mpr hlog_le
  have hrpow_le : (Real.log (N : ℝ) / Real.log 2) ^ (1 + ε) ≤ (j : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow (div_nonneg hlogN.le hlog2_pos.le) hdiv_le (by linarith)
  have hdenom_pos : 0 < (Real.log (N : ℝ) / Real.log 2) ^ (1 + ε) :=
    Real.rpow_pos_of_pos (div_pos hlogN hlog2_pos) _
  have hjpow_pos : 0 < (j : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hj_pos _
  have hdy_j : (r k (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε) := hJ0 j hj_ge
  have h2j_real : (2 : ℝ) ^ j ≤ 2 * (N : ℝ) := by exact_mod_cast h2j_le
  have hrmono : (r k N : ℝ) ≤ (r k (2 ^ j) : ℝ) := by
    exact_mod_cast r_mono k hN_lt_2j.le
  have hCbound : (r k N : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε) := by
    calc
      (r k N : ℝ) ≤ (r k (2 ^ j) : ℝ) := hrmono
      _ ≤ (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε) := hdy_j
      _ ≤ (2 * (N : ℝ)) / (j : ℝ) ^ (1 + ε) :=
        div_le_div_of_nonneg_right h2j_real hjpow_pos.le
      _ ≤ (2 * (N : ℝ)) / (Real.log (N : ℝ) / Real.log 2) ^ (1 + ε) :=
        div_le_div_of_nonneg_left (by positivity) hdenom_pos hrpow_le
      _ = (2 * (N : ℝ)) / (Real.log (N : ℝ) ^ (1 + ε) / Real.log 2 ^ (1 + ε)) := by
        rw [Real.div_rpow hlogN.le hlog2_pos.le]
      _ = C * (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε) := by
        dsimp only [C]
        rw [div_div_eq_mul_div]
        ring
  have hd : 0 < Real.log (N : ℝ) ^ (1 + ε / 2) := Real.rpow_pos_of_pos hlogN _
  have he : 0 < Real.log (N : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hlogN _
  have hsplit : Real.log (N : ℝ) ^ (1 + ε) =
      Real.log (N : ℝ) ^ (1 + ε / 2) * Real.log (N : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add hlogN]
    congr 1
    ring
  have habsorb : C * (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε) ≤
      (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε / 2) := by
    rw [hsplit, div_le_div_iff₀ (mul_pos hd he) hd]
    calc
      C * (N : ℝ) * Real.log (N : ℝ) ^ (1 + ε / 2)
          ≤ Real.log (N : ℝ) ^ (ε / 2) * (N : ℝ) * Real.log (N : ℝ) ^ (1 + ε / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hN_pos.le) hd.le
      _ = (N : ℝ) * (Real.log (N : ℝ) ^ (1 + ε / 2) * Real.log (N : ℝ) ^ (ε / 2)) := by ring
  exact hCbound.trans habsorb
