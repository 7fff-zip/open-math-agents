import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4
import Mathlib.Analysis.PSeries

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2

open Erdos142 Filter

/-- The four-term specialization of the density bound in Theorem 1.1 of
Quasipolynomial Bounds for Arithmetic Progressions. -/
def H1 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (A : Set ℕ).IsAPOfLengthFree 4 →
      (A.card : ℝ) ≤ C * N * Real.exp (-c * (Real.log N) ^ ε)

/-- On any geometric sequence of scales, stretched exponential decay in the
logarithm eventually beats inverse square decay in the scale index. -/
def H2 : Prop :=
  ∀ b C c ε : ℝ, 1 < b → 0 < C → 0 < c → 0 < ε →
    ∀ᶠ j : ℕ in atTop,
      C * Real.exp (-c * ((j : ℝ) * Real.log b) ^ ε) ≤ ((j : ℝ) ^ 2)⁻¹

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4.H1 := by
  rintro ⟨C, c, ε, hC, hc, hε, hcard⟩ hdecay
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4.H1
  refine Summable.of_norm_bounded_eventually_nat (g := fun j : ℕ ↦ ((j : ℝ) ^ 2)⁻¹)
    (Real.summable_nat_pow_inv.mpr (by norm_num)) ?_
  filter_upwards [eventually_ge_atTop 1, hdecay 4 C c ε (by norm_num) hC hc hε]
    with j hj htail
  obtain ⟨A, hA, hfree, he⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R3.exists_maximizer (k := 4) (by decide) (4 ^ j)
  have hN : 2 ≤ 4 ^ j := by
    calc 2 ≤ 4 ^ 1 := by decide
         _ ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) hj
  have h := hcard (4 ^ j) hN A hA hfree
  push_cast at h
  rw [Real.log_pow] at h
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), he]
  apply le_trans _ htail
  apply (div_le_iff₀ (by positivity)).mpr
  calc (A.card : ℝ) ≤ _ := h
       _ = _ := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2
