import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3

open Erdos142 Filter Real
open scoped BigOperators

/-- Transfer extremal interval density to weighted mass. Partitioning an extremizer
into short intervals supplies blocks of at least its density at each scale.
Translate one such block into each shell from 4^j to (5/4) * 4^j.
A three-term progression meeting two shells is impossible by the spacing.
The shells between the square root of N and N supply order log N blocks. -/
def H1 : Prop :=
  ∀ s : ℝ, 0 < s → ∀ k : ℕ, 3 ≤ k → ∃ D : ℝ, 0 < D ∧
    ∀ᶠ N : ℕ in atTop, ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (A : Set ℕ).IsAPOfLengthFree k ∧
      (r k N : ℝ) * log (N : ℝ) ^ (1 + s) ≤
        (N : ℝ) * (D * ∑ n ∈ A, log (n : ℝ) ^ s / (n : ℝ))

/-- Weighted reciprocal mass bound for finite progression-free sets.
The mass bound may depend on the progression length. -/
def H2 : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ k : ℕ, 3 ≤ k → k % 3 = 0 → ∃ B : ℝ,
    ∀ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k →
      (∑ n ∈ A, log (n : ℝ) ^ s / (n : ℝ)) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30.H1 := by
  rintro pack ⟨s, hs, mass⟩
  have hh : 0 < s / 2 := half_pos hs
  refine ⟨s / 2, hh, ?_⟩
  intro k hk hmod
  obtain ⟨D, hD, hpack⟩ := pack s hs k hk
  obtain ⟨B, hB⟩ := mass k hk hmod
  have hl : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun N : ℕ ↦ log (N : ℝ) ^ (s / 2)) atTop atTop :=
    (tendsto_rpow_atTop hh).comp hl
  filter_upwards [hpack, hl.eventually_gt_atTop 0, hp.eventually_ge_atTop (D * B)]
    with N hN hlog hlarge
  obtain ⟨A, _, hfree, hA⟩ := hN
  change 0 < log (N : ℝ) at hlog
  change D * B ≤ log (N : ℝ) ^ (s / 2) at hlarge
  apply (le_div_iff₀ (rpow_pos_of_pos hlog _)).mpr
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hlog (s / 2))
  calc
    (r k N : ℝ) * log (N : ℝ) ^ (1 + s / 2) * log (N : ℝ) ^ (s / 2)
        = (r k N : ℝ) * log (N : ℝ) ^ (1 + s) := by
          rw [mul_assoc, ← rpow_add hlog]
          ring_nf
    _ ≤ _ := hA
    _ ≤ (N : ℝ) * (D * B) := by
      gcongr
      exact hB A hfree
    _ ≤ (N : ℝ) * log (N : ℝ) ^ (s / 2) := by gcongr

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R3
