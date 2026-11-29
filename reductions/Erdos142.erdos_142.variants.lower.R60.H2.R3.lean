import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3

open Erdos142 Filter Real

/-- Uniform weighted reciprocal-sum bound over finite progression-free sets. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 3 ∨ k % 7 = 4) →
    ∃ s C : ℝ, 0 < s ∧ 0 < C ∧ ∀ A : Finset ℕ,
      (A : Set ℕ).IsAPOfLengthFree k →
        ∑ n ∈ A, log (n : ℝ) ^ s / n ≤ C

/-- Average the weight captured by translates of an extremizer, clipping each
translate to the interval. Each pair of points determines one translation
and there are at most twice the interval length many translations. -/
def H2 : Prop :=
  ∀ (k N : ℕ) (w : ℕ → ℝ) (C : ℝ), 0 < N → 0 ≤ C →
    (∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (A : Set ℕ).IsAPOfLengthFree k →
      ∑ n ∈ A, w n ≤ C) →
    (r k N : ℝ) * (∑ n ∈ Finset.Icc 1 N, w n) ≤ (2 * C) * N

/-- Summing the weights between the square root of N and N gains a full
logarithm and leaves room to absorb any fixed multiplicative constant. -/
def H3 : Prop :=
  ∀ s D : ℝ, 0 < s → 0 < D → ∀ᶠ N : ℕ in atTop,
    D * log (N : ℝ) ^ (1 + s / 2) ≤
      ∑ n ∈ Finset.Icc 1 N, log (n : ℝ) ^ s / n

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R60.H2 := by
  intro hsum havg hgrowth k hk hres
  obtain ⟨s, C, hs, hC, hfree⟩ := hsum k hk hres
  refine ⟨s / 2, by positivity, ?_⟩
  filter_upwards [hgrowth s (2 * C) hs (by positivity), eventually_gt_atTop (1 : ℕ)]
    with N hmass hN
  have hlog := log_pos (show (1 : ℝ) < N by exact_mod_cast hN)
  apply (le_div_iff₀ (rpow_pos_of_pos hlog _)).mpr
  apply (le_of_mul_le_mul_left _ (show 0 < 2 * C by positivity))
  calc
    2 * C * ((r k N : ℝ) * log (N : ℝ) ^ (1 + s / 2)) =
        (r k N : ℝ) * (2 * C * log (N : ℝ) ^ (1 + s / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ _ := havg k N _ C (by omega) hC.le (fun A _ hA => hfree A hA)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3
