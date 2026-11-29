import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14

/-! A logarithmically weighted reciprocal sum controls the density on dyadic intervals. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2

open Erdos142 Filter Real

/-- A uniform third logarithmic moment of the reciprocal sum. The quantitative
density estimate of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
gives this by summation over dyadic intervals: the density on the t-th interval
eventually beats every inverse power of t. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C : ℕ, ∀ S : Finset ℕ, (S : Set ℕ).IsAPOfLengthFree k →
    ∑ n ∈ S, ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ) ≤ C

/-- Translate a maximal free subset of [1,2^t] by 2^t. Translation preserves
freeness and each new point contributes at least t^3 / 2^(t+1). -/
def H2 : Prop :=
  ∀ k t : ℕ, 4 ≤ k → ∃ S : Finset ℕ, (S : Set ℕ).IsAPOfLengthFree k ∧
    (t : ℝ) ^ 3 * (r k (2 ^ t) : ℝ) ≤
      (2 * (2 : ℝ) ^ t) * ∑ n ∈ S, ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14.H2 := by
  intro moment shift k hk
  obtain ⟨C, hC⟩ := moment k hk
  refine ⟨2, by norm_num, eventually_atTop.mpr ⟨8 * C, fun i hi => ?_⟩⟩
  let j := i / 2
  let t := 2 ^ j
  have hj : 4 * C ≤ j := by dsimp [j]; omega
  have ht : 4 * C ≤ t := hj.trans (Nat.lt_two_pow_self.le)
  have hscale : 2 ^ i ≤ 2 * t ^ 2 := by
    calc
      2 ^ i ≤ 2 ^ (j * 2 + 1) := Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega)
      _ = 2 * t ^ 2 := by rw [pow_succ, pow_mul]; exact Nat.mul_comm _ _
  obtain ⟨S, hS, hmass⟩ := shift k t hk
  have hbound := hmass.trans (mul_le_mul_of_nonneg_left (hC S hS) (by positivity))
  have hnat : t ^ 3 * r k (2 ^ t) ≤ 2 * 2 ^ t * C := by exact_mod_cast hbound
  have hcost : 2 ^ i * (2 * C) ≤ t ^ 3 := calc
    2 ^ i * (2 * C) ≤ (2 * t ^ 2) * (2 * C) := Nat.mul_le_mul_right _ hscale
    _ = t ^ 2 * (4 * C) := by ring
    _ ≤ t ^ 2 * t := Nat.mul_le_mul_left _ ht
    _ = t ^ 3 := by ring
  refine ⟨2 ^ t, by positivity, ?_, ?_⟩
  · push_cast
    rw [Real.log_pow, Real.rpow_two]
    have hlog : log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hle : (t : ℝ) * log 2 ≤ t := by nlinarith [mul_nonneg (Nat.cast_nonneg t) (sub_nonneg.mpr hlog)]
    have hnonneg : 0 ≤ (t : ℝ) * log 2 := by positivity
    calc
      ((t : ℝ) * log 2) ^ 2 ≤ (t : ℝ) ^ 2 := by gcongr
      _ ≤ (2 : ℝ) ^ i := by
        exact_mod_cast (show t ^ 2 ≤ 2 ^ i by
          change (2 ^ j) ^ 2 ≤ 2 ^ i
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega))
  · apply Nat.le_of_mul_le_mul_left (c := t ^ 3) _ (by dsimp [t]; positivity)
    calc
      t ^ 3 * (2 ^ i * r k (2 ^ t)) = 2 ^ i * (t ^ 3 * r k (2 ^ t)) := by ring
      _ ≤ 2 ^ i * (2 * 2 ^ t * C) := Nat.mul_le_mul_left _ hnat
      _ = (2 ^ i * (2 * C)) * 2 ^ t := by ring
      _ ≤ t ^ 3 * 2 ^ t := Nat.mul_le_mul_right _ hcost

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2
