import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51

/-! Transfer a progression bound for reflection-symmetric sets to arbitrary sets
by extracting a large fiber of the pair-sum map. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2

open Erdos142 Filter Real

/-- Group ordered pairs by their sum. A largest fiber projects injectively
onto a subset closed under reflection about the half-sum. -/
def H1 : Prop :=
  ∀ N : ℕ, 0 < N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    ∃ B ⊆ A, (∃ s : ℕ, ∀ x ∈ B, ∃ y ∈ B, x + y = s) ∧
      A.card ^ 2 ≤ (2 * N) * B.card

/-- The progression estimate restricted to sets with a reflection symmetry.
The fifth power allows for the square-density loss in taking a sum fiber. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 5 = 3 ∨ k % 5 = 4 → ∀ᶠ N : ℕ in atTop,
    ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N →
      (∃ s : ℕ, ∀ x ∈ B, ∃ y ∈ B, x + y = s) →
      (B : Set ℕ).IsAPOfLengthFree k →
      (B.card : ℝ) * log (N : ℝ) ^ 5 ≤ N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51.H2 := by
  intro hfiber hsym
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hres
  have hlog := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsym k hk hres, hlog.eventually_ge_atTop 2, eventually_gt_atTop (0 : ℕ)]
    with N hBnd hL hN
  change 2 ≤ log (N : ℝ) at hL
  have hpos : 0 < log (N : ℝ) := by linarith
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  have hcard (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hf : (A : Set ℕ).IsAPOfLengthFree k) :
      (A.card : ℝ) ≤ N / log (N : ℝ) ^ 2 := by
    obtain ⟨B, hBA, hs, hc⟩ := hfiber N hN A hA
    have hfree : (B : Set ℕ).IsAPOfLengthFree k := fun T hT hAP => hf T (hT.trans hBA) hAP
    have hb := hBnd B (hBA.trans hA) hs hfree
    have hreal : (A.card : ℝ) ^ 2 ≤ (2 * N : ℝ) * B.card := by exact_mod_cast hc
    have hb' : 2 * ((B.card : ℝ) * log (N : ℝ) ^ 4) ≤ N := by
      calc
        _ ≤ log (N : ℝ) * ((B.card : ℝ) * log (N : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right hL (by positivity)
        _ = (B.card : ℝ) * log (N : ℝ) ^ 5 := by ring
        _ ≤ N := hb
    apply (le_div_iff₀ (sq_pos_of_pos hpos)).2
    have hsquare : ((A.card : ℝ) * log (N : ℝ) ^ 2) ^ 2 ≤ (N : ℝ) ^ 2 := by
      calc
        _ = (A.card : ℝ) ^ 2 * log (N : ℝ) ^ 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hreal (by positivity : 0 ≤ log (N : ℝ) ^ 4)
        _ = (N : ℝ) * (2 * ((B.card : ℝ) * log (N : ℝ) ^ 4)) := by ring
        _ ≤ (N : ℝ) * N := mul_le_mul_of_nonneg_left hb' (by positivity)
        _ = _ := by ring
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsquare
  have hnat : r k N ≤ ⌊(N : ℝ) / log (N : ℝ) ^ 2⌋₊ := by
    unfold r Set.IsAPOfLengthFree.maxCard
    apply csSup_le'
    rintro _ ⟨A, hA, hf, rfl⟩
    exact Nat.le_floor (hcard A hA hf)
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2
