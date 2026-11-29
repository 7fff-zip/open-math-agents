import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40

/-! Count four-term progressions by their first two residues. On a short interval
each modular progression lifts to an integer one in either orientation. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2

open Erdos142 Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R40 (apFree_iff exists_maximizer littleO_of_blockDensity)

/-- A cyclic supersaturation estimate at inverse-square logarithmic density.
Varnavides averaging over translates of short progressions with odd step
gives this from the quasipolynomial interval bound: take the sample length
L equal to the integer part of the sixteenth root of the modulus m.
At density α, averaging gives at least an α/2 fraction of samples of
density at least α/2. Each such sample contains a four-term progression.
A fixed first pair occurs in at most L cubed samples: choose its two
indices, then their difference times the sample step is prescribed modulo
m, giving at most L possible steps. The first index fixes the translate. -/
def H1 : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.range (4 * 4 ^ j) →
    4 ^ j ≤ (j + 1) ^ 2 * A.card →
    2 * 8 ^ j ≤ ((A ×ˢ A).filter (fun p => ∃ c ∈ A, ∃ d ∈ A,
      Nat.ModEq (4 * 4 ^ j) (p.1 + c) (2 * p.2) ∧
      Nat.ModEq (4 * 4 ^ j) (p.2 + d) (2 * c))).card

/-- Exact rectification, including the diagonal and the two orientations.
Both sums in each midpoint congruence lie strictly below the modulus. -/
def H2 : Prop :=
  ∀ (N m : ℕ) (A : Finset ℕ), 2 * N < m → A ⊆ Finset.Icc 1 N →
    ((A ×ˢ A).filter (fun p => ∃ c ∈ A, ∃ d ∈ A,
      Nat.ModEq m (p.1 + c) (2 * p.2) ∧
      Nat.ModEq m (p.2 + d) (2 * c))).card =
    A.card + 2 * ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧
      ∀ i ∈ Finset.range 4, p.1 + i * (p.2 - p.1) ∈ A)).card

lemma block_bound (hcyc : H1) (hlift : H2) :
    ∀ᶠ j : ℕ in atTop, (j + 1) ^ 2 * r 4 (4 ^ j) < 4 ^ j := by
  filter_upwards [hcyc] with j hj
  obtain ⟨A, hA, hf, hcard⟩ := exists_maximizer (by decide : 1 < 4) (4 ^ j)
  rw [hcard]
  by_contra! hdense
  have hp : 0 < (4 : ℕ) ^ j := by positivity
  have hsub : A ⊆ Finset.range (4 * 4 ^ j) := by
    intro x hx
    have := (Finset.mem_Icc.mp (hA hx)).2
    exact Finset.mem_range.mpr (by omega)
  have hc := hj A hsub hdense
  rw [hlift _ _ A (by omega) hA] at hc
  have he : ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧
      ∀ i ∈ Finset.range 4, p.1 + i * (p.2 - p.1) ∈ A)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p h
    obtain ⟨hlt, hmem⟩ := (Finset.mem_filter.mp h).2
    exact (apFree_iff (by decide : 1 < 4)).mp hf
      ⟨p.1, p.2 - p.1, by omega, fun i hi => hmem i (Finset.mem_range.mpr hi)⟩
  rw [he] at hc
  have hsize : A.card ≤ 4 ^ j := by simpa using Finset.card_le_card hA
  have hpow : (4 : ℕ) ^ j ≤ 8 ^ j := Nat.pow_le_pow_left (by decide) j
  simp only [Finset.card_empty, mul_zero, add_zero] at hc
  omega

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40.H2 := by
  intro hcyc hlift
  apply littleO_of_blockDensity (by decide : 1 < 4)
  intro δ hδ
  obtain ⟨J, hJ⟩ := exists_nat_gt (1 / δ)
  filter_upwards [block_bound hcyc hlift, eventually_ge_atTop J] with j hb hj
  have hjR : (J : ℝ) ≤ j := by exact_mod_cast hj
  have hone : 1 ≤ δ * (j + 1 : ℝ) := by
    have := (div_lt_iff₀ hδ).mp hJ
    nlinarith [mul_nonneg (sub_nonneg.mpr hjR) hδ.le]
  have hcoef : (j : ℝ) ≤ δ * (j + 1 : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hone (show 0 ≤ (j + 1 : ℝ) by positivity)]
  have hbR : (j + 1 : ℝ) ^ 2 * (r 4 (4 ^ j) : ℝ) ≤ (4 : ℝ) ^ j := by
    exact_mod_cast hb.le
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (δ * (j + 1 : ℝ) ^ 2) * r 4 (4 ^ j) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbR hδ.le

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2
