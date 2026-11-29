import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31

/-! # Dyadic decay from uniform harmonic tails and translation averaging

Credit: @bennybuoy
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2

open Erdos142 Filter Finset
open scoped Topology

/-- Uniform harmonic tails for finite progression-free sets. This is the
qualitative form of Corollary 11.5 of Quasipolynomial Bounds for Arithmetic
Progressions, restricted to the lengths needed here. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 0 → ∀ ε : ℝ, 0 < ε → ∃ m : ℕ,
    ∀ A : Finset ℕ, (∀ a ∈ A, 2 ^ m ≤ a) → (A : Set ℕ).IsAPOfLengthFree k →
      ∑ a ∈ A, (a : ℝ)⁻¹ < ε

/-- Weighted translation averaging on an interval. Intersect the test set
with integer translates of an extremizer in [1,N]. Each test point occurs
in exactly as many translates as the extremizer has points, and at most
2N translates meet the interval. -/
def H2 : Prop :=
  ∀ k N : ℕ, 3 ≤ k → 0 < N → ∀ T : Finset ℕ, T ⊆ Icc 1 N →
    ∀ w : ℕ → ℝ, (∀ x ∈ T, 0 ≤ w x) →
      ∃ A : Finset ℕ, A ⊆ T ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
        (r k N : ℝ) / N * (∑ x ∈ T, w x) ≤ 2 * ∑ a ∈ A, w a

lemma harmonic_block (b : ℕ) (hb : 0 < b) :
    (1 / 2 : ℝ) ≤ ∑ x ∈ Ico b (b * 2), (x : ℝ)⁻¹ := by
  calc
    (1 / 2 : ℝ) = (b : ℝ) * ((b * 2 : ℕ) : ℝ)⁻¹ := by
      push_cast
      field_simp
    _ = ∑ _x ∈ Ico b (b * 2), ((b * 2 : ℕ) : ℝ)⁻¹ := by
      simp [Nat.card_Ico, show b * 2 - b = b by omega]
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hx
      exact inv_anti₀ (by exact_mod_cast hb.trans_le hlo) (by exact_mod_cast hhi.le)

lemma harmonic_window (m j : ℕ) (hmj : m ≤ j) :
    ((j : ℝ) - m) / 2 ≤ ∑ x ∈ Ico ((2 : ℕ) ^ m) (2 ^ j), (x : ℝ)⁻¹ := by
  induction j, hmj using Nat.le_induction with
  | base => simp
  | succ j hmj ih =>
    have hb := harmonic_block (2 ^ j) (by positivity)
    rw [pow_succ, ← sum_Ico_consecutive (fun x : ℕ => (x : ℝ)⁻¹)
      (Nat.pow_le_pow_right (by decide) hmj) (show 2 ^ j ≤ 2 ^ j * 2 by omega)]
    push_cast
    linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31.H1 := by
  intro htail havg k hk heven
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := htail k hk heven (ε / 8) (by positivity)
  filter_upwards [eventually_ge_atTop (2 * m)] with j hj
  let T := Ico (2 ^ m) (2 ^ j)
  have hT : T ⊆ Icc 1 (2 ^ j) := by
    intro x hx
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hx
    exact mem_Icc.mpr ⟨(Nat.one_le_pow _ _ (by decide)).trans hlo, hhi.le⟩
  obtain ⟨A, hAT, hfree, hmass⟩ := havg k (2 ^ j) hk (by positivity) T hT
    (fun x => (x : ℝ)⁻¹) (by intros; positivity)
  have hsmall := hm A (fun x hx => (mem_Ico.mp (hAT hx)).1) hfree
  let ρ := (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  push_cast at hmass
  change ρ * (∑ x ∈ T, (x : ℝ)⁻¹) ≤ 2 * ∑ a ∈ A, (a : ℝ)⁻¹ at hmass
  have hj' : 2 * (m : ℝ) ≤ j := by exact_mod_cast hj
  have hwindow := harmonic_window m j (by omega)
  have hquarter : (j : ℝ) / 4 ≤ ∑ x ∈ T, (x : ℝ)⁻¹ := by
    dsimp [T]
    linarith
  have hproduct := (mul_le_mul_of_nonneg_left hquarter hρ).trans hmass
  change dist ((j : ℝ) * ρ) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R2
