import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32

/-! A colouring without monochromatic progressions gives an upper bound on the
number of colours needed. Comparing it with a multicolour van der Waerden
threshold cancels the logarithmic cost of covering by translates. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3

open Erdos142 Filter Real

/-- Quantitative multicolour van der Waerden bound for lengths divisible by five. -/
def H1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 3 ≤ k → 5 ∣ k → ∀ᶠ N : ℕ in atTop,
    ∀ q : ℕ, (q : ℝ) ≤ 4 * log (N : ℝ) ^ (2 + ε) →
    ∀ c : ℕ → Fin q, ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧
      ∀ i < k, a + i * d ≤ N ∧ c (a + i * d) = c a

/-- Covering estimate. Translates of an extremal set can colour the interval:
at each stage a translate covers at least the fraction r(k,N)/(2N) of the
uncovered points, by averaging the shifts from 1-N to N-1. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∃ (q : ℕ) (c : ℕ → Fin q),
      (q : ℝ) * (r k N : ℝ) ≤ 4 * log (N : ℝ) * (N : ℝ) ∧
      ¬ ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧
        ∀ i < k, a + i * d ≤ N ∧ c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32.H1 := by
  rintro ⟨ε, hε, hRamsey⟩ hCover
  refine ⟨ε, hε, ?_⟩
  intro k hk hdiv
  filter_upwards [hRamsey k hk hdiv, hCover k hk, eventually_gt_atTop (1 : ℕ)]
    with N hMono hColour hN
  obtain ⟨q, c, hcost, hfree⟩ := hColour
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hq : 4 * log (N : ℝ) ^ (2 + ε) < (q : ℝ) :=
    lt_of_not_ge (fun h => hfree (hMono q h c))
  rw [show 2 + ε = 1 + (1 + ε) by ring, rpow_add hlog, rpow_one] at hq
  apply (le_div_iff₀ (rpow_pos_of_pos hlog _)).2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4 * log (N : ℝ))
  calc
    4 * log (N : ℝ) * ((r k N : ℝ) * log (N : ℝ) ^ (1 + ε)) =
      (4 * (log (N : ℝ) * log (N : ℝ) ^ (1 + ε))) * (r k N : ℝ) := by ring
    _ ≤ (q : ℝ) * (r k N : ℝ) := mul_le_mul_of_nonneg_right hq.le (by positivity)
    _ ≤ _ := hcost

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3
