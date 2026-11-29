import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7

/-! Recover the extremal bound at an arbitrary interval length by averaging
over the dyadic block lengths between its fourth root and its full length. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3

open Erdos142 Filter Asymptotics Real Finset
open scoped Topology

/-- Cover an interval by blocks of length b. Translation preserves progression
freeness and the last, possibly incomplete, block costs at most one full block. -/
def H1 : Prop :=
  ∀ k b N : ℕ, 3 ≤ k → 0 < b → b ≤ N →
    r k N * b ≤ 2 * N * r k b

/-- Weighted mean density on the dyadic scales with exponents in [m, 2m).
The factor m gives each scale its logarithmic weight. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Tendsto (fun m : ℕ =>
    ∑ i ∈ range m, (m : ℝ) * (r k (2 ^ (m + i)) : ℝ) / (2 : ℝ) ^ (m + i))
    atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R7.H1 := by
  intro cover mean k hk
  apply isLittleO_iff.mpr
  intro c hc
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((mean k hk).eventually
    (gt_mem_nhds (show (0 : ℝ) < c / 32 by positivity)))
  apply eventually_atTop.2
  refine ⟨2 ^ (2 * (M + 1)), fun N hN => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  let t := Nat.log 2 N
  let m := t / 2
  have ht : 2 * (M + 1) ≤ t := Nat.le_log_of_pow_le (by decide) hN
  have hm : M ≤ m := by dsimp [m]; omega
  have hmpos : 1 ≤ m := by dsimp [m]; omega
  have hindex : t + 1 ≤ 4 * m := by dsimp [m]; omega
  have hlog : log (N : ℝ) ≤ 4 * (m : ℝ) := calc
    log (N : ℝ) ≤ log ((2 : ℝ) ^ (t + 1)) := by
      apply Real.log_le_log (by exact_mod_cast hNpos)
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
    _ = ((t + 1 : ℕ) : ℝ) * log 2 := Real.log_pow _ _
    _ ≤ ((t + 1 : ℕ) : ℝ) * 1 := by
      gcongr
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 4 * (m : ℝ) := by simpa using (show ((t + 1 : ℕ) : ℝ) ≤ 4 * (m : ℝ) by exact_mod_cast hindex)
  have hsum := Finset.sum_le_sum (s := range m) (f := fun _ : ℕ => (m : ℝ) * r k N)
    (g := fun i => 2 * (N : ℝ) * ((m : ℝ) * r k (2 ^ (m+i)) / (2 : ℝ) ^ (m+i))) (by
      intro i hi
      have hi' := mem_range.mp hi
      have hb : 2 ^ (m+i) ≤ N := Nat.pow_le_of_le_log hNpos.ne' (by dsimp [m,t] at *; omega)
      have h := cover k _ N hk (by positivity) hb
      have h' : (r k N : ℝ) * (2 : ℝ) ^ (m+i) ≤ 2 * (N : ℝ) * r k (2 ^ (m+i)) := by
        exact_mod_cast h
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℝ) ≤ m)])
  rw [← Finset.mul_sum (range m) _ (2 * (N : ℝ))] at hsum
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  have hsmall := hM m hm
  change (∑ i ∈ range m, (m : ℝ) * r k (2 ^ (m+i)) / (2 : ℝ) ^ (m+i)) < c / 32 at hsmall
  have hbound := hsum.trans (mul_le_mul_of_nonneg_left hsmall.le (by positivity))
  have hNlarge : 1 < N := lt_of_lt_of_le (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega)) hN
  have hpos := Real.log_pos (show 1 < (N : ℝ) by exact_mod_cast hNlarge)
  change ‖(r k N : ℝ)‖ ≤ c * ‖(N : ℝ) / log (N : ℝ) ^ (2 : ℝ)‖
  rw [Real.rpow_two, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hpos)]
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hlog 2)
    (by positivity : (0 : ℝ) ≤ r k N)
  nlinarith

end OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3
