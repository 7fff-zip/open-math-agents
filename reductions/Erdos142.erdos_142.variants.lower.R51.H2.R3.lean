import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51

/-! Compare two estimates for the same count of three-term progressions.
The threshold is subquadratic but exceeds every fixed power of N below two
for sufficiently large N. The exponent twenty leaves room for the losses
in passing from a quantitative Roth bound to a count by averaging. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3

open Erdos142 Filter Real

/-- Quantitative Roth supersaturation at density one over log squared.
Each ordered pair of endpoints of the first gap gives at most one triple. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (N : ℝ) / log (N : ℝ) ^ 2 < A.card →
    (N : ℝ) ^ 2 / exp ((log (log (N : ℝ))) ^ 20) <
      (((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card : ℝ)

/-- A short-to-long progression counting bound in the style of Erdős problem 179.
Count all triples, with multiplicity over common differences. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 5 = 3 ∨ k % 5 = 4 → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → (A : Set ℕ).IsAPOfLengthFree k →
      (((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card : ℝ) ≤
        (N : ℝ) ^ 2 / exp ((log (log (N : ℝ))) ^ 20)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51.H2 := by
  intro hRoth hCount
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hres
  filter_upwards [hRoth, hCount k hk hres] with N hLower hUpper
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  let b := (N : ℝ) / log (N : ℝ) ^ 2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hmax : r k N ≤ ⌊b⌋₊ := by
    unfold r Set.IsAPOfLengthFree.maxCard
    apply csSup_le'
    rintro _ ⟨A, hA, hfree, rfl⟩
    apply Nat.le_floor
    exact le_of_not_gt fun h => (hLower A hA h).not_ge (hUpper A hA hfree)
  exact (Nat.cast_le.mpr hmax).trans (Nat.floor_le hb)

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3
