import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R3
import Mathlib

/-!
# Bookkeeping for residue classes under exp(A log(4N/|S|)^B) ≤ N

Step H1 of reduction R1.H2.R3.H1.R4.H2.R1.H2.R3 of Erdős 142 (reduction by @Dolcruz): for
1 ≤ q ≤ 12, A ≥ 4, B ≥ 1 and nonempty S ⊆ [1, N] with E = exp(A log(4N/|S|)^B) ≤ N, one has
N ≥ 256, and for every residue r < q the class r + q j, 1 ≤ j ≤ (N - r) / q, is nonempty, stays
in [1, N] and has length at least N / E. Elementary arithmetic.

Proof. As |S| ≤ N, log(4N/|S|) ≥ log 4 ≥ 1, so its B-th power is at least log 4 and
E ≥ exp(4 log 4) = 256; hence N ≥ 256. Then N - r ≥ q, the terms r + q j with
j ≤ (N - r) / q are at most N, and (N - r) / q > (N - 24) / 12 ≥ N / 256 ≥ N / E.
-/

namespace OMAWindowBook

/-- Bookkeeping for residue classes mod q ≤ 12 under exp(A log(4N/|S|)^B) ≤ N with A ≥ 4,
B ≥ 1: the hypothesis forces N ≥ 256, every class r + q j has at least one term in [1, N],
its terms stay in [1, N], and its length (N - r) / q is at least N / exp(A log(4N/|S|)^B). -/
theorem win (q N : ℕ) (S : Finset ℕ) (A B : ℝ) (hq1 : 1 ≤ q) (hq12 : q ≤ 12) (hA : 4 ≤ A)
    (hB : 1 ≤ B) (hS : S ⊆ Finset.Icc 1 N) (hc : 0 < S.card)
    (hE : Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ)) :
    256 ≤ N ∧
      (∀ r : ℕ, r < q → 1 ≤ (N - r) / q) ∧
      (∀ r : ℕ, r < q → ∀ j ∈ Finset.Icc 1 ((N - r) / q), r + q * j ∈ Finset.Icc 1 N) ∧
      (∀ r : ℕ, r < q →
        (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤
          (((N - r) / q : ℕ) : ℝ)) := by
  have hcR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hc
  have hcN : (S.card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_le_card hS
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact_mod_cast h
  have h4 : (4 : ℝ) ≤ 4 * (N : ℝ) / (S.card : ℝ) := by
    rw [le_div_iff₀ hcR]
    linarith
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog256 : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (4 * (N : ℝ) / (S.card : ℝ)) := ⟨_, rfl⟩
  rw [← hL] at hE ⊢
  have hL4 : Real.log 4 ≤ L := by
    rw [hL]
    exact Real.log_le_log (by norm_num) h4
  have hL1 : 1 ≤ L := by linarith
  have hLB : L ≤ L ^ B := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1 hB
    rwa [Real.rpow_one] at h
  have hexp : Real.log 256 ≤ A * L ^ B := by
    have h := mul_le_mul hA hLB (by linarith) (by linarith : (0 : ℝ) ≤ A)
    linarith
  have h256 : (256 : ℝ) ≤ Real.exp (A * L ^ B) := by
    have h := Real.exp_le_exp.mpr hexp
    rwa [Real.exp_log (by norm_num)] at h
  have hN256R : (256 : ℝ) ≤ (N : ℝ) := le_trans h256 hE
  have hN256 : 256 ≤ N := by exact_mod_cast hN256R
  refine ⟨hN256, ?_, ?_, ?_⟩
  · intro r hr
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  · intro r hr j hj
    have hj' := Finset.mem_Icc.mp hj
    have h1 : j * q ≤ N - r := (Nat.le_div_iff_mul_le (by omega)).mp hj'.2
    have h2 : 1 * 1 ≤ j * q := Nat.mul_le_mul hj'.1 hq1
    rw [Finset.mem_Icc, Nat.mul_comm q j]
    omega
  · intro r hr
    obtain ⟨d, hd⟩ : ∃ d : ℕ, d = (N - r) / q := ⟨_, rfl⟩
    rw [← hd]
    have h1 : N - r < q * (d + 1) := by
      rw [hd]
      exact Nat.lt_mul_div_succ _ (by omega)
    have h2 : q * (d + 1) ≤ 12 * (d + 1) := Nat.mul_le_mul_right _ hq12
    have h3 : N < 12 * (d + 1) + 12 := by omega
    have h3R : (N : ℝ) < 12 * ((d : ℝ) + 1) + 12 := by exact_mod_cast h3
    have hEpos : 0 < Real.exp (A * L ^ B) := Real.exp_pos _
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    rw [div_le_iff₀ hEpos]
    calc (N : ℝ) ≤ (d : ℝ) * 256 := by linarith
      _ ≤ (d : ℝ) * Real.exp (A * L ^ B) := mul_le_mul_of_nonneg_left h256 hd0

end OMAWindowBook

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R3.H1 :=
  fun q N S A B hq1 hq12 hA hB hS hc hE => OMAWindowBook.win q N S A B hq1 hq12 hA hB hS hc hE
