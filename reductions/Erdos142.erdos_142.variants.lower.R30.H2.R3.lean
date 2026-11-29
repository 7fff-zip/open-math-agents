import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30

/-! Compare interval supersaturation for triples with a diameter-free extremal count. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3

open Erdos142 Filter Real

/- Count an increasing triple by its first two terms.  The equation for
the last term uses natural subtraction only after the order test. -/

/-- Quantitative Roth supersaturation in an interval at logarithmic density. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (N : ℝ) / (log N) ^ 2 < A.card →
    (N : ℝ) ^ 2 / exp ((log (log N)) ^ 16) <
      ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card

/-- An ambient-interval-independent upper bound for the number of triples
in a set of at most N integers avoiding a fixed longer progression. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → (k % 3 = 1 ∨ k % 3 = 2) → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A.card ≤ N → (A : Set ℕ).IsAPOfLengthFree k →
      (((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card : ℝ) ≤
        (N : ℝ) ^ 2 / exp ((log (log N)) ^ 16)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R30.H2 := by
  intro hRoth hFree
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hmod
  filter_upwards [hRoth, hFree k hk hmod] with N hDense hSparse
  have hnonneg : 0 ≤ (N : ℝ) / (log N) ^ 2 := by positivity
  have hmax : r k N ≤ ⌊(N : ℝ) / (log N) ^ 2⌋₊ := by
    apply csSup_le'
    rintro m ⟨A, hA, hf, rfl⟩
    apply Nat.le_floor
    apply le_of_not_gt
    intro hlarge
    have hcard : A.card ≤ N := by simpa using Finset.card_le_card hA
    exact (hDense A hA hlarge).not_ge (hSparse A hcard hf)
  have hreal := (Nat.cast_le (α := ℝ)).mpr hmax
  rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  exact hreal.trans (Nat.floor_le hnonneg)

end OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3
