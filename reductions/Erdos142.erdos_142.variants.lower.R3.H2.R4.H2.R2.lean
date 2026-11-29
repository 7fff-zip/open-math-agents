import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4
import Mathlib.Analysis.PSeries

/-! Cauchy condensation for extremal progression-free densities at powers of four. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2

open Erdos142 Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- A sparse-scale consequence of the quantitative density bound in
Quasipolynomial Bounds for Arithmetic Progressions (OpenAI, 2026).
Only intervals of length 4^(2^m) are needed. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ᶠ m : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ (2 ^ m)) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      (S.card : ℝ) ≤ (4 : ℝ) ^ (2 ^ m : ℕ) * (C * Real.exp (-c * (m : ℝ) ^ (1 + η)))

/-- A superlinear exponent absorbs both the condensation weight and a geometric tail. -/
def H2 : Prop :=
  ∀ C c η : ℝ, 0 < C → 0 < c → 0 < η →
    ∀ᶠ m : ℕ in atTop,
      (2 : ℝ) ^ m * (C * Real.exp (-c * (m : ℝ) ^ (1 + η))) ≤ (1 / 2 : ℝ) ^ m

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4.H2 := by
  intro hsets htail k hk
  have hk' : 1 < k := by omega
  let f : ℕ → ℝ := fun j ↦ (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j
  have hf (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  apply (summable_condensed_iff_of_nonneg hf (fun {_ _} _ h ↦ blockDensity_antitone hk' h)).mp
  obtain ⟨C, c, η, hC, hc, hη, hb⟩ := hsets k hk
  have hg : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply Summable.of_norm_bounded_eventually hg
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hb, htail C c η hC hc hη] with m hm ht
  obtain ⟨S, hS, hfree, he⟩ := exists_maximizer hk' (4 ^ (2 ^ m))
  have hcard := hm S hS ((apFree_iff hk').mp hfree)
  have hd : f (2 ^ m) ≤ C * Real.exp (-c * (m : ℝ) ^ (1 + η)) := by
    dsimp [f]
    rw [he]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hcard)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hf _))]
  exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans ht

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2
