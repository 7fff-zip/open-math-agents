import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1

open Filter Finset

-- The inverse-square-log interval estimate for progression-free sets.
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
    ∀ S : Finset ℕ, S ⊆ range N →
      (¬ ∃ b s : ℕ, 0 < s ∧ ∀ i < k, b + i * s ∈ S) →
      (S.card : ℝ) * (Real.log N) ^ 2 ≤ D * N

-- Finite transference by taking a largest color class and its least residues.
-- A positive step in a progression among these residues is smaller than p.
def H2 : Prop :=
  ∀ p k q : ℕ, p.Prime → 2 ≤ k →
    ∀ (c : ZMod p → Fin q) (B : Finset (ZMod p)),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
        a + (i : ZMod p) * d ∈ B ∧ c (a + (i : ZMod p) * d) = c a) →
      ∃ S : Finset ℕ, S ⊆ range p ∧ B.card ≤ q * S.card ∧
        ¬ ∃ b s : ℕ, 0 < s ∧ ∀ i < k, b + i * s ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1.H2 := by
  intro hbound htransfer
  refine ⟨1, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  intro k hk
  obtain ⟨D, hD, hN⟩ := hbound k hk
  have hlog : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hN, hlog.eventually_gt_atTop (4 * D + 1)] with p hfree hlarge
  intro hp c B hB
  by_contra hnone
  obtain ⟨S, hS, hcard, hno⟩ := htransfer p k _ hp (by omega) c B hnone
  have hboundS := hfree S hS hno
  simp only [one_mul] at hcard
  have hreal : (B.card : ℝ) ≤ (⌈Real.log (p : ℝ)⌉₊ : ℝ) * S.card := by
    exact_mod_cast hcard
  have hround := Nat.ceil_lt_add_one (show 0 ≤ Real.log (p : ℝ) by linarith)
  have hbudget : (⌈Real.log (p : ℝ)⌉₊ : ℝ) ≤ 2 * Real.log p := by linarith
  have hhalf := hreal.trans (mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg _))
  have hmass : (p : ℝ) ≤ 4 * Real.log p * S.card := by linarith
  have hscale := mul_le_mul_of_nonneg_right hmass (show 0 ≤ Real.log (p : ℝ) by linarith)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hstrict := mul_lt_mul_of_pos_left (show 4 * D < Real.log p by linarith) hp0
  nlinarith only [hscale, hstrict, hboundS]

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1_H2_R1
