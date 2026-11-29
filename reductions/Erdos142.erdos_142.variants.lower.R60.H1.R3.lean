import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60

/-! Extracting a symmetric subset by a popular pair sum costs one square of the density. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3

open Erdos142 Filter Real

-- Among at most 2N pair sums, a largest fibre gives a symmetric subset.
def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N →
    ∃ (s : ℕ) (B : Finset ℕ), B ⊆ A ∧
      (∀ x ∈ B, ∃ y ∈ B, x + y = s) ∧
      A.card ^ 2 ≤ 2 * N * B.card

-- Only sets invariant under reflection about a single centre occur here.
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∀ᶠ N : ℕ in atTop, ∀ (s : ℕ) (B : Finset ℕ), B ⊆ Finset.Icc 1 N →
      (∀ x ∈ B, ∃ y ∈ B, x + y = s) →
      (B : Set ℕ).IsAPOfLengthFree k →
      2 * (B.card : ℝ) * (log (N : ℝ)) ^ 4 ≤ N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60.H1 := by
  intro extract symmetric k hk hmod
  refine ⟨1, by norm_num, ?_⟩
  filter_upwards [symmetric k hk hmod, eventually_gt_atTop (1 : ℕ)] with N hsym hN
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hnonempty : Set.Nonempty {m : ℕ | ∃ A : Finset ℕ,
      ∃ _ : A ⊆ Finset.Icc 1 N, ∃ _ : (A : Set ℕ).IsAPOfLengthFree k, A.card = m} := by
    refine ⟨0, ∅, by simp, ?_, rfl⟩
    intro T hT hp
    have hempty : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    subst T
    exact (Set.not_isAPOfLength_empty (by exact_mod_cast (by omega : 0 < k)) hp).elim
  obtain ⟨A, hA, hfree, hcard⟩ := Nat.sSup_mem hnonempty (by
    refine ⟨N, ?_⟩
    rintro m ⟨A, hA, _, rfl⟩
    simpa using Finset.card_le_card hA)
  change A.card = r k N at hcard
  obtain ⟨s, B, hBA, hreflect, hsize⟩ := extract N A hA
  have hBfree : (B : Set ℕ).IsAPOfLengthFree k :=
    fun T hT hp => hfree T (hT.trans (by exact_mod_cast hBA)) hp
  have hb := hsym s B (hBA.trans hA) hreflect hBfree
  have ha : (A.card : ℝ) ^ 2 ≤ 2 * (N : ℝ) * (B.card : ℝ) := by exact_mod_cast hsize
  have hsquare : ((A.card : ℝ) * log (N : ℝ) ^ 2) ^ 2 ≤ (N : ℝ) ^ 2 := by
    calc
      _ = (A.card : ℝ) ^ 2 * log (N : ℝ) ^ 4 := by ring
      _ ≤ (2 * (N : ℝ) * B.card) * log (N : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right ha (by positivity)
      _ = (N : ℝ) * (2 * B.card * log (N : ℝ) ^ 4) := by ring
      _ ≤ (N : ℝ) * N := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  rw [← hcard]
  rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  apply (le_div_iff₀ (sq_pos_of_pos hlog)).mpr
  exact le_of_sq_le_sq hsquare (by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3
