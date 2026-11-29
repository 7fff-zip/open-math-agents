import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4

/-! At the scale `N = 4 ^ j`, the logarithmic saving in the finite-set bound
becomes a stretched exponential in `j` with rate `c * (Real.log 4) ^ ε`. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R1

open Erdos142 Filter

/-- The finite-set bound of Theorem 1.1 of Quasipolynomial Bounds for Arithmetic
Progressions, restricted to the progression lengths needed here. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree k →
      (S.card : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * (Real.log N) ^ ε)

/-- A stretched exponential is summable for every positive exponent and rate. -/
def H2 : Prop :=
  ∀ d ε : ℝ, 0 < d → 0 < ε → Summable (fun j : ℕ ↦ Real.exp (-d * (j : ℝ) ^ ε))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4.H2 := by
  intro hbound hsum k hk
  obtain ⟨C, c, ε, _, hc, hε, hcard⟩ := hbound k hk
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let d := c * (Real.log 4) ^ ε
  have hd : 0 < d := mul_pos hc (Real.rpow_pos_of_pos hlog _)
  refine Summable.of_norm_bounded_eventually_nat ((hsum d ε hd hε).mul_left C) ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  obtain ⟨S, hS, hfree, hmax⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R3.exists_maximizer (by omega : 1 < k) (4 ^ j)
  have hN : 2 ≤ (4 : ℕ) ^ j := le_trans (by decide : 2 ≤ 4 ^ 1)
    (pow_le_pow_right₀ (by decide) hj)
  have hb := hcard (4 ^ j) S hN hS hfree
  push_cast at hb
  rw [Real.log_pow, Real.mul_rpow (Nat.cast_nonneg _) hlog.le] at hb
  have hexp : -c * ((j : ℝ) ^ ε * Real.log 4 ^ ε) = -d * (j : ℝ) ^ ε := by
    dsimp [d]
    ring
  rw [hexp] at hb
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity), hmax]
  exact hb.trans_eq (by ring)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R1
