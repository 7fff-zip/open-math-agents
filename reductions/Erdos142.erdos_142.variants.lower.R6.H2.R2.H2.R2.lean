import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2

/-! Transfer of a cyclic progression count to a progression-free interval. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2

/-- Cyclic Varnavides estimate, counting ordered starts and differences, including zero.
The quasipolynomial density threshold suffices by averaging over affine copies
of an interval at the threshold for half the density. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧
    ∀ (p : ℕ) [Fact p.Prime] (T : Finset (ZMod p)), 0 < T.card →
      (p : ℝ) ^ 2 ≤ Real.exp (C * Real.log (2 * (p : ℝ) / T.card) ^ B) *
        (((Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun z => ∀ i ∈ Finset.range k, z.1 + (i : ZMod p) * z.2 ∈ T)).card : ℝ)

/-- A prime between twice and four times the interval length gives a model
in which consecutive integer differences cannot differ by a nonzero multiple
of the modulus. Only the diagonal pairs survive for a progression-free set. -/
def H2 : Prop :=
  ∀ (k N : ℕ) (S : Finset ℕ), 5 ≤ k → 2 ≤ N → S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree k →
    ∃ (p : ℕ) (_hp : Fact p.Prime), 2 * N < p ∧ p ≤ 4 * N ∧
      ∃ T : Finset (ZMod p), T.card = S.card ∧
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun z => ∀ i ∈ Finset.range k, z.1 + (i : ZMod p) * z.2 ∈ T)).card = S.card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2.H2 := by
  intro hcount hmodel k hk
  obtain ⟨C, B, hC, hB, hcyc⟩ := hcount k hk
  have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ B :=
    Real.one_le_rpow (by norm_num) (by linarith)
  refine ⟨C * 3 ^ B, B, 1, one_le_mul_of_one_le_of_one_le hC hpow, hB, zero_lt_one, ?_⟩
  intro N S hN hS hfree hpos hsize
  obtain ⟨p, hp, hlo, hhi, T, hcard, hdiag⟩ := hmodel k N S hk hN hS hfree
  have h := hcyc p T (hcard ▸ hpos)
  rw [hdiag, hcard] at h
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hpos
  have hsn : (S.card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_card hS).trans_eq (Nat.card_Icc 1 N)
  have hp₁ : (N : ℝ) < p := by exact_mod_cast (show N < p by omega)
  have hp₂ : (p : ℝ) ≤ 4 * N := by exact_mod_cast hhi
  let x := 2 * (N : ℝ) / S.card
  have hx : 2 ≤ x := (le_div_iff₀ hs).mpr (by linarith)
  have hxpos : 0 < x := by linarith
  have hp_pos := hn.trans hp₁
  have hy : 0 < 2 * (p : ℝ) / S.card := by positivity
  have hy' : 2 * (p : ℝ) / S.card ≤ 4 * x := by
    dsimp [x]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  have hlog : Real.log (2 * (p : ℝ) / S.card) ≤ 3 * Real.log x := by
    have hx₂ := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    have ht := Real.log_le_log hy hy'
    rw [Real.log_mul (by norm_num) hxpos.ne', show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)] at ht
    linarith
  have hy₁ : 1 ≤ 2 * (p : ℝ) / S.card := (le_div_iff₀ hs).mpr (by linarith)
  have hb := Real.rpow_le_rpow (Real.log_nonneg hy₁) hlog (by linarith : 0 ≤ B)
  rw [Real.mul_rpow (by norm_num) (Real.log_nonneg (by linarith : 1 ≤ x))] at hb
  have he : Real.exp (C * Real.log (2 * (p : ℝ) / S.card) ^ B) ≤ N := by
    apply le_trans (Real.exp_le_exp.mpr _) hsize
    change C * _ ≤ C * 3 ^ B * x.log ^ B
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by linarith)
  have hle := h.trans (mul_le_mul_of_nonneg_right he hs.le)
  have hlast := mul_le_mul_of_nonneg_left hsn hn.le
  exfalso
  nlinarith [mul_pos (sub_pos.mpr hp₁) (show 0 < (p : ℝ) + N by linarith)]

end OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H2_R2
