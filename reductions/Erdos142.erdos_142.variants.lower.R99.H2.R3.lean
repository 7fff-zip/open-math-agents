import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R3

open Erdos142 Filter Real
open scoped BigOperators

-- Quantitative decay of reciprocal mass on a logarithmic window.
def H1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 3 ≤ k → 4 ≤ k % 7 → ∀ c : ℝ, 0 < c →
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc (Nat.sqrt N + 1) N →
      (A : Set ℕ).IsAPOfLengthFree k →
      ∑ a ∈ A, (a : ℝ)⁻¹ ≤ c / (log (N : ℝ)) ^ ε

-- Average translates of an extremal set against the reciprocal weight on the
-- window. Each point of the window has one contributing shift per extremal
-- point, and fewer than twice the interval length many shifts are needed.
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 3 ≤ k →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc (Nat.sqrt N + 1) N ∧
      (A : Set ℕ).IsAPOfLengthFree k ∧
      (r k N : ℝ) * log (N : ℝ) / (5 * (N : ℝ)) ≤ ∑ a ∈ A, (a : ℝ)⁻¹

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99.H2 := by
  rintro ⟨ε, hε, hmass⟩ havg
  refine ⟨ε, hε, ?_⟩
  intro k hk hmod
  filter_upwards [hmass k hk hmod (1 / 5) (by norm_num), havg,
    eventually_gt_atTop (1 : ℕ)] with N hupper hlower hN
  obtain ⟨A, hA, hfree, hweight⟩ := hlower k hk
  have h := hweight.trans (hupper A hA hfree)
  have hNat : 1 < (N : ℝ) := by exact_mod_cast hN
  have hLog := Real.log_pos hNat
  have hPow := Real.rpow_pos_of_pos hLog ε
  rw [Real.rpow_add hLog, Real.rpow_one]
  apply (le_div_iff₀ (mul_pos hLog hPow)).2
  have hscale : 0 < 5 * (N : ℝ) := by linarith
  have hprod := (div_le_div_iff₀ hscale hPow).mp h
  linarith only [hprod, mul_assoc (r k N : ℝ) (log (N : ℝ)) ((log (N : ℝ)) ^ ε)]

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R3
