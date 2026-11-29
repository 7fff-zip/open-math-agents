import OMAReductions.R_Erdos1057_erdos_1057_R1
import Mathlib

/-! The dyadic power lower bound for the Carmichael count gives `log C(x) / log x → 1`
(the upper bound is `C(x) ≤ x + 1`). -/

namespace C1057

open Nat Real Filter Set
open scoped Topology Classical

/-- Carmichael numbers in `[0, t]`. -/
noncomputable def N (t : ℕ) : ℕ := ((Finset.Iic t).filter IsCarmichael).card

lemma C_eq (x : ℝ) (hx : 0 ≤ x) : Erdos1057.carmichaelCounting x = (N ⌊x⌋₊ : ℝ) := by
  unfold Erdos1057.carmichaelCounting N
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp [Nat.le_floor_iff hx, and_comm]

lemma N_mono {s t : ℕ} (h : s ≤ t) : N s ≤ N t :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Iic_subset_Iic.mpr h))

lemma N_le (t : ℕ) : N t ≤ t + 1 := by
  unfold N
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem bridge : OMA.R_Erdos1057_erdos_1057_R1.H1 := by
  intro hK
  rw [tendsto_order]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · -- lower bound
    intro a ha
    obtain ⟨K, hKgt⟩ := exists_nat_gt (2 / (1 - a) + 2)
    have h1a : 0 < 1 - a := by linarith
    have hK2 : (2 : ℝ) ≤ K := by
      have : 0 ≤ 2 / (1 - a) := by positivity
      linarith
    have hK1 : 1 ≤ K := by exact_mod_cast (show (1 : ℝ) ≤ K by linarith)
    have hKa : 2 < (K : ℝ) * (1 - a) := by
      have h := (div_lt_iff₀ h1a).mp (show 2 / (1 - a) < K by linarith)
      linarith
    obtain ⟨M, hM⟩ := hK K hK1
    set T : ℕ := max M (max ⌈a * K⌉₊ 1) with hT
    filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ T)] with x hx
    have hT1 : 1 ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
    have hx2 : (2 : ℝ) ≤ x := le_trans (by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ T := pow_le_pow_right₀ (by norm_num) hT1) hx
    have hx0 : 0 ≤ x := by linarith
    have hfl : 2 ^ T ≤ ⌊x⌋₊ := by
      apply Nat.le_floor; push_cast; exact hx
    have hfl0 : ⌊x⌋₊ ≠ 0 := by
      have : 0 < 2 ^ T := by positivity
      omega
    set m := Nat.log 2 ⌊x⌋₊ with hm
    have hmT : T ≤ m := Nat.le_log_of_pow_le (by norm_num) hfl
    have hMm : M ≤ m := le_trans (le_max_left _ _) hmT
    have hmaK : a * K ≤ m := by
      have : ⌈a * K⌉₊ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmT
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
    have hpow : 2 ^ m ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 hfl0
    have hlt : ⌊x⌋₊ < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    -- the count
    set c := N (2 ^ m) with hc
    have hcK : 2 ^ (m * (K - 1)) ≤ c ^ K := hM m hMm
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0, zero_pow (by omega)] at hcK
        exact absurd hcK (Nat.not_le.mpr (Nat.two_pow_pos _))
      · exact h0
    have hCc : (c : ℝ) ≤ Erdos1057.carmichaelCounting x := by
      rw [C_eq x hx0]; exact_mod_cast N_mono hpow
    have hc1R : (1 : ℝ) ≤ c := by exact_mod_cast hc1
    -- logs
    have hlogc : (m : ℝ) * ((K : ℝ) - 1) * Real.log 2 ≤ K * Real.log c := by
      have h := Real.log_le_log (by positivity) (show ((2 ^ (m * (K - 1)) : ℕ) : ℝ) ≤ ((c ^ K : ℕ) : ℝ)
        by exact_mod_cast hcK)
      rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at h
      have hcast : (((m * (K - 1) : ℕ)) : ℝ) = (m : ℝ) * ((K : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hK1]; simp
      rw [hcast] at h
      push_cast at h
      linarith
    have hlogC : Real.log c ≤ Real.log (Erdos1057.carmichaelCounting x) :=
      Real.log_le_log (by linarith) hCc
    have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
    have hLup : Real.log x < ((m : ℝ) + 1) * Real.log 2 := by
      have h1 : x < ((2 ^ (m + 1) : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one x
        have h2 : ((⌊x⌋₊ : ℕ) : ℝ) + 1 ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
        linarith
      have h3 := Real.log_lt_log (by linarith) h1
      push_cast at h3
      rw [Real.log_pow] at h3
      push_cast at h3
      linarith
    have hm1 : 1 ≤ m := le_trans hT1 hmT
    have hc2 : 2 ≤ c := by
      by_contra hlt2
      have hc1' : c = 1 := by omega
      rw [hc1', one_pow] at hcK
      have : 2 ≤ 2 ^ (m * (K - 1)) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m * (K - 1)) := Nat.pow_le_pow_right (by norm_num)
              (by
                have : 2 ≤ K := by exact_mod_cast hK2
                exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
      omega
    have hlogc0 : 0 < Real.log c := Real.log_pos (by exact_mod_cast (show 1 < c by omega))
    rw [lt_div_iff₀ hLpos]
    rcases le_or_gt a 0 with ha0 | ha0
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg ha0 hLpos.le]
    · -- a (m+1) K ≤ m (K-1)
      have hKR : (0 : ℝ) < K := by linarith
      have hkey : a * ((m : ℝ) + 1) * K ≤ (m : ℝ) * ((K : ℝ) - 1) := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
      have : a * ((m : ℝ) + 1) * Real.log 2 ≤ Real.log c := by
        have h4 : a * ((m : ℝ) + 1) * K * Real.log 2 ≤ K * Real.log c := by
          nlinarith [mul_le_mul_of_nonneg_right hkey hl2.le]
        nlinarith
      nlinarith [mul_lt_mul_of_pos_left hLup ha0]
  · -- upper bound
    intro b hb
    have hb1 : 0 < b - 1 := by linarith
    filter_upwards [eventually_ge_atTop (max 2 (Real.exp (Real.log 2 / (b - 1) + 1)))] with x hx
    have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
    have hx0 : 0 ≤ x := by linarith
    have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
    have hLbig : Real.log 2 / (b - 1) + 1 ≤ Real.log x := by
      rw [← Real.log_exp (Real.log 2 / (b - 1) + 1)]
      exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hx)
    have hl2b : Real.log 2 < (b - 1) * Real.log x := by
      have := (div_le_iff₀ hb1).mp (show Real.log 2 / (b - 1) ≤ Real.log x - 1 by linarith)
      nlinarith
    have hC : Erdos1057.carmichaelCounting x ≤ 2 * x := by
      rw [C_eq x hx0]
      have h1 : ((N ⌊x⌋₊ : ℕ) : ℝ) ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast N_le _
      have h2 : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0
      push_cast at h1
      linarith
    have hC0 : 0 ≤ Erdos1057.carmichaelCounting x := by
      unfold Erdos1057.carmichaelCounting; positivity
    have hlogC : Real.log (Erdos1057.carmichaelCounting x) ≤ Real.log 2 + Real.log x := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      rcases hC0.lt_or_eq with h | h
      · exact Real.log_le_log h hC
      · rw [← h, Real.log_zero]; exact Real.log_nonneg (by nlinarith)
    rw [div_lt_iff₀ hLpos]
    linarith

end C1057

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_R1.H1 := C1057.bridge
