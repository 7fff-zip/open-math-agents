import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R3

open Erdos142 Real Filter

/-- A quantitative multicolour van der Waerden bound, expressed using covers.
Assigning each point to its first covering class converts any cover to a colouring. -/
def H1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 3 ≤ k → k % 7 ≤ 3 → ∀ᶠ N : ℕ in atTop,
    ∀ (t : ℕ) (A : Fin t → Set ℕ),
      (∀ x ∈ Set.Icc 1 N, ∃ i, x ∈ A i) →
      (∀ i, (A i).IsAPOfLengthFree k) →
      4 * log (N : ℝ) ^ (2 + ε) ≤ (t : ℝ)

/-- Covering estimate from translated copies of an extremal set. For a random
integer shift from an interval of size 2N, each point is hit with probability
at least r k N / (2N). A logarithmic factor suffices to hit every point. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∃ (t : ℕ) (A : Fin t → Set ℕ),
      (∀ x ∈ Set.Icc 1 N, ∃ i, x ∈ A i) ∧
      (∀ i, (A i).IsAPOfLengthFree k) ∧
      (t : ℝ) * (r k N : ℝ) ≤ 4 * (N : ℝ) * log (N : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99.H1 := by
  rintro ⟨ε, hε, hcolors⟩ hcover
  refine ⟨ε, hε, ?_⟩
  intro k hk hmod
  filter_upwards [hcolors k hk hmod, hcover k hk, eventually_gt_atTop (1 : ℕ)]
    with N hmin ⟨t, A, hfull, hfree, hcost⟩ hN
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have h := (mul_le_mul_of_nonneg_right (hmin t A hfull hfree)
    (show 0 ≤ (r k N : ℝ) by positivity)).trans hcost
  rw [show (2 : ℝ) + ε = (1 + ε) + 1 by ring, rpow_add hlog, rpow_one] at h
  apply (le_div_iff₀ (rpow_pos_of_pos hlog _)).mpr
  apply le_of_mul_le_mul_right (a := 4 * log (N : ℝ)) _ (by positivity)
  linarith only [h, show 4 * (log (N : ℝ) ^ (1 + ε) * log (N : ℝ)) * (r k N : ℝ) =
    (r k N : ℝ) * log (N : ℝ) ^ (1 + ε) * (4 * log (N : ℝ)) by ring,
    show 4 * (N : ℝ) * log (N : ℝ) = (N : ℝ) * (4 * log (N : ℝ)) by ring]

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R3
