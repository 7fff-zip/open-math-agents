import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10

/-!
A maximal packing of disjoint three-term arithmetic progressions covers all but a
three-term-progression-free remainder. The two estimates control the packing number and
the size of that remainder. Halving the exponent saving absorbs the factor from counting
three points per progression.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1

open Erdos142 Filter Real

/-- The quantitative Roth estimate for the uncovered points of a packing. -/
def H1 : Prop :=
  ∀ p : ℝ, 0 < p → ∀ᶠ N : ℕ in atTop, ∀ B : Finset ℕ,
    B ⊆ Finset.Icc 1 N → (B : Set ℕ).IsAPOfLengthFree 3 →
    (B.card : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ p

/-- Bound the number of disjoint triples whose union avoids a progression of odd length k. -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 3 ≤ k → k % 2 = 1 → ∀ᶠ N : ℕ in atTop,
    ∀ F : Finset (Finset ℕ), (F : Set (Finset ℕ)).PairwiseDisjoint id →
      (∀ T ∈ F, T ⊆ Finset.Icc 1 N ∧ (T : Set ℕ).IsAPOfLength 3) →
      ((F.biUnion id : Finset ℕ) : Set ℕ).IsAPOfLengthFree k →
      (F.card : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + δ)

/-- Greedily remove disjoint triples until the remainder is free of triples. -/
lemma pack_triples (A : Finset ℕ) :
    ∃ (B : Finset ℕ) (F : Finset (Finset ℕ)), B ⊆ A ∧
      (B : Set ℕ).IsAPOfLengthFree 3 ∧ (F : Set (Finset ℕ)).PairwiseDisjoint id ∧
      (∀ T ∈ F, T ⊆ A ∧ (T : Set ℕ).IsAPOfLength 3) ∧
      A.card = B.card + 3 * F.card := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hfree : (A : Set ℕ).IsAPOfLengthFree 3
    · exact ⟨A, ∅, Finset.Subset.rfl, hfree, by simp, by simp, by simp⟩
    simp only [Set.IsAPOfLengthFree, not_forall] at hfree
    obtain ⟨s, hs, hap, _⟩ := hfree
    have hfin := A.finite_toSet.subset hs
    let T := hfin.toFinset
    have hcoe : (T : Set ℕ) = s := hfin.coe_toFinset
    have hT : T ⊆ A := by simpa only [← Finset.coe_subset, hcoe] using hs
    have htriple : (T : Set ℕ).IsAPOfLength 3 := hcoe.symm ▸ hap
    have hcard : T.card = 3 := by exact_mod_cast (by simpa using htriple.card : (T.card : ℕ∞) = 3)
    obtain ⟨B, F, hB, hfB, hdisj, hF, hcount⟩ :=
      ih (A \ T) (Finset.sdiff_ssubset hT (Finset.card_pos.mp (by omega)))
    have hsep (U : Finset ℕ) (hU : U ∈ F) : Disjoint T U :=
      Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp ((hF U hU).1 hy)).2 hx
    have hnew : T ∉ F := fun h => by
      have h := hsep T h
      simp at h
      simp [h] at hcard
    refine ⟨B, insert T F, hB.trans Finset.sdiff_subset, hfB, ?_, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact hdisj.insert fun U hU _ => hsep U hU
    · intro U hU
      rcases Finset.mem_insert.mp hU with rfl | hU
      · exact ⟨hT, htriple⟩
      · exact ⟨(hF U hU).1.trans Finset.sdiff_subset, (hF U hU).2⟩
    · rw [Finset.card_insert_of_notMem hnew]
      have := Finset.card_sdiff_add_card_eq_card hT
      omega

lemma extremizer (k N : ℕ) (hk : 3 ≤ k) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
      A.card = r k N := by
  let C : Set ℕ := {m | ∃ A : Finset ℕ, ∃ _ : A ⊆ Finset.Icc 1 N,
    ∃ _ : (A : Set ℕ).IsAPOfLengthFree k, A.card = m}
  have hne : C.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, rfl⟩
    intro s hs hap
    have hs0 : s = ∅ := Set.subset_empty_iff.mp (by simpa using hs)
    exact (Set.not_isAPOfLength_empty (by exact_mod_cast (show 0 < k by omega)) (hs0 ▸ hap)).elim
  have hbdd : BddAbove C := by
    refine ⟨(Finset.Icc 1 N).card, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    exact Finset.card_le_card hS
  obtain ⟨A, hA, hfree, hcard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨A, hA, hfree, hcard⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10.H2 := by
  intro roth ⟨δ, hδ, packing⟩
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro k hk hodd
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgrow := (tendsto_rpow_atTop (half_pos hδ)).comp hlog
  filter_upwards [roth (1 + δ) (by linarith), packing k hk hodd,
    hlog.eventually (eventually_gt_atTop (0 : ℝ)),
    hgrow.eventually (eventually_ge_atTop (4 : ℝ))] with N hroth hpack hpos hfour
  obtain ⟨A, hA, hfree, hmax⟩ := extremizer k N hk
  obtain ⟨B, F, hB, hBfree, hdisj, hF, hsize⟩ := pack_triples A
  have hunion : F.biUnion id ⊆ A := Finset.biUnion_subset.mpr fun T hT => (hF T hT).1
  have hb := hroth B (hB.trans hA) hBfree
  have hf := hpack F hdisj (fun T hT => ⟨(hF T hT).1.trans hA, (hF T hT).2⟩)
    (fun s hs => hfree s (hs.trans (Finset.coe_subset.mpr hunion)))
  have hs : (r k N : ℝ) = B.card + 3 * (F.card : ℝ) := by exact_mod_cast hmax.symm.trans hsize
  have hL : 0 < log (N : ℝ) := hpos
  have h4 : 4 ≤ log (N : ℝ) ^ (δ / 2) := hfour
  calc
    (r k N : ℝ) ≤ 4 * ((N : ℝ) / log (N : ℝ) ^ (1 + δ)) := by linarith
    _ ≤ log (N : ℝ) ^ (δ / 2) * ((N : ℝ) / log (N : ℝ) ^ (1 + δ)) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (N : ℝ) / log (N : ℝ) ^ (1 + δ / 2) := by
      rw [show 1 + δ = (1 + δ / 2) + δ / 2 by ring, rpow_add hL]
      field_simp

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1
