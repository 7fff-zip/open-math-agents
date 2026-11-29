import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1
import Mathlib

/-!
# Summable block densities give summable reciprocals

Step H2 of reduction R40.H4.R1.H1.R1 of Erdős 142 (reduction by @bennybuoy): if the densities
|A ∩ [1, 4^j]| / 4^j are summable over j, then the reciprocals of the elements of A are
summable. An elementary blocking argument.

Proof. For n ≥ 1 let j(n) be the least j with n ≤ 4^j (`Nat.clog 4 n`); then 4^j(n) ≤ 4n
(`pow_clog_le`), so 1/n ≤ 4 / 4^j(n). Grouping the elements of A ∩ [1, 4^J] by j(n), the sum of
their reciprocals is at most the sum over j ≤ J of 4 |A ∩ [1, 4^j]| / 4^j, which is at most
4 times the sum of the series. The partial sums of the nonnegative series of reciprocals are
therefore bounded (`recip`).
-/

namespace OMARecipBlocks

theorem pow_clog_le (n : ℕ) (hn : 1 ≤ n) : 4 ^ Nat.clog 4 n ≤ 4 * n := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 4) h
    have hpos : 0 < Nat.clog 4 n := Nat.clog_pos (by norm_num) h
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hc, Nat.pred_succ] at h1
    rw [hc, pow_succ]
    omega
  · have h1 : n = 1 := by omega
    rw [h1, Nat.clog_one_right]
    norm_num

/-- If the densities of A in [1, 4^j] are summable, then the reciprocals of A are summable:
group n by the least j with n ≤ 4^j, where 1/n ≤ 4 / 4^j. -/
theorem recip (A : Set ℕ) [DecidablePred (· ∈ A)]
    (hs : Summable (fun j : ℕ =>
      (((Finset.Icc 1 (4 ^ j)).filter (· ∈ A)).card : ℝ) / (4 : ℝ) ^ j)) :
    Summable (A.indicator (fun n : ℕ => (n : ℝ)⁻¹)) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun j : ℕ =>
      (((Finset.Icc 1 (4 ^ j)).filter (· ∈ A)).card : ℝ) / (4 : ℝ) ^ j := ⟨_, rfl⟩
  rw [← ha] at hs
  have haj : ∀ j, a j = (((Finset.Icc 1 (4 ^ j)).filter (· ∈ A)).card : ℝ) / (4 : ℝ) ^ j := by
    intro j
    rw [ha]
  have ha0 : ∀ j, 0 ≤ a j := by
    intro j
    rw [haj j]
    positivity
  have hf0 : ∀ n : ℕ, 0 ≤ A.indicator (fun n : ℕ => (n : ℝ)⁻¹) n := by
    intro n
    exact Set.indicator_nonneg (fun x _ => by positivity) n
  have hfz : A.indicator (fun n : ℕ => (n : ℝ)⁻¹) 0 = 0 := by
    simp [Set.indicator]
  have hblock : ∀ J : ℕ, ∑ n ∈ Finset.Icc 1 (4 ^ J), A.indicator (fun n : ℕ => (n : ℝ)⁻¹) n
      ≤ ∑ j ∈ Finset.range (J + 1), 4 * a j := by
    intro J
    have h1 : ∑ n ∈ Finset.Icc 1 (4 ^ J), A.indicator (fun n : ℕ => (n : ℝ)⁻¹) n
        = ∑ n ∈ (Finset.Icc 1 (4 ^ J)).filter (· ∈ A), (n : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [Set.indicator_apply]
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun n => Nat.clog 4 n)
      (t := Finset.range (J + 1))]
    · refine Finset.sum_le_sum (fun j _ => ?_)
      have hsub : ((Finset.Icc 1 (4 ^ J)).filter (· ∈ A)).filter (fun n => Nat.clog 4 n = j)
          ⊆ (Finset.Icc 1 (4 ^ j)).filter (· ∈ A) := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hn.1.1.1, ?_⟩, hn.1.2⟩
        rw [← hn.2]
        exact Nat.le_pow_clog (by norm_num) n
      have hterm : ∀ n ∈ ((Finset.Icc 1 (4 ^ J)).filter (· ∈ A)).filter
          (fun n => Nat.clog 4 n = j), (n : ℝ)⁻¹ ≤ 4 / (4 : ℝ) ^ j := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn
        have hn1 : 1 ≤ n := hn.1.1.1
        have hp := pow_clog_le n hn1
        rw [hn.2] at hp
        have hpR : (4 : ℝ) ^ j ≤ 4 * (n : ℝ) := by exact_mod_cast hp
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        rw [inv_eq_one_div, div_le_div_iff₀ hnR (by positivity)]
        linarith
      calc ∑ n ∈ ((Finset.Icc 1 (4 ^ J)).filter (· ∈ A)).filter (fun n => Nat.clog 4 n = j),
            (n : ℝ)⁻¹
          ≤ ∑ _n ∈ ((Finset.Icc 1 (4 ^ J)).filter (· ∈ A)).filter
              (fun n => Nat.clog 4 n = j), 4 / (4 : ℝ) ^ j := Finset.sum_le_sum hterm
        _ = ((((Finset.Icc 1 (4 ^ J)).filter (· ∈ A)).filter
              (fun n => Nat.clog 4 n = j)).card : ℝ) * (4 / (4 : ℝ) ^ j) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((Finset.Icc 1 (4 ^ j)).filter (· ∈ A)).card : ℝ) * (4 / (4 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
              (by positivity)
        _ = 4 * a j := by
            rw [haj j]
            ring
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.clog_le_of_le_pow hn.1.2)
  refine summable_of_sum_range_le (c := 4 * ∑' j, a j) hf0 (fun M => ?_)
  have h1 : ∑ n ∈ Finset.range M, A.indicator (fun n : ℕ => (n : ℝ)⁻¹) n
      = ∑ n ∈ (Finset.range M).erase 0, A.indicator (fun n : ℕ => (n : ℝ)⁻¹) n :=
    (Finset.sum_erase _ hfz).symm
  have hsub : (Finset.range M).erase 0 ⊆ Finset.Icc 1 (4 ^ M) := by
    intro n hn
    rw [Finset.mem_erase, Finset.mem_range] at hn
    rw [Finset.mem_Icc]
    have h := Nat.lt_pow_self (by norm_num : 1 < 4) (n := M)
    omega
  calc ∑ n ∈ Finset.range M, A.indicator (fun n : ℕ => (n : ℝ)⁻¹) n
      = ∑ n ∈ (Finset.range M).erase 0, A.indicator (fun n : ℕ => (n : ℝ)⁻¹) n := h1
    _ ≤ ∑ n ∈ Finset.Icc 1 (4 ^ M), A.indicator (fun n : ℕ => (n : ℝ)⁻¹) n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf0 n)
    _ ≤ ∑ j ∈ Finset.range (M + 1), 4 * a j := hblock M
    _ = 4 * ∑ j ∈ Finset.range (M + 1), a j := by rw [Finset.mul_sum]
    _ ≤ 4 * ∑' j, a j :=
        mul_le_mul_of_nonneg_left
          (Summable.sum_le_tsum (Finset.range (M + 1)) (fun j _ => ha0 j) hs) (by norm_num)

end OMARecipBlocks

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R1_H1_R1.H2 :=
  fun A _ hs => OMARecipBlocks.recip A hs
