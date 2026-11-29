import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31

/-! A maximal packing of disjoint three-term progressions leaves a remainder
controlled by the quantitative Roth estimate. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1

open Erdos142 Filter Finset
open scoped Topology

/-- The quantitative Roth estimate at dyadic lengths. -/
def H1 : Prop :=
  Tendsto (fun j : ℕ => (j : ℝ) * ((r 3 (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) atTop (𝓝 0)

/-- The long-progression estimate restricted to unions of disjoint three-term progressions. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k % 2 = 1 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j : ℕ in atTop, ∀ F : Finset (Finset ℕ),
      (∀ T ∈ F, (T : Set ℕ).IsAPOfLength 3) →
      (F : Set (Finset ℕ)).PairwiseDisjoint id →
      F.biUnion id ⊆ Icc 1 (2 ^ j) →
      ((F.biUnion id : Finset ℕ) : Set ℕ).IsAPOfLengthFree k →
      (j : ℝ) * (((F.biUnion id).card : ℝ) / (2 : ℝ) ^ j) < ε

/-- Greedily remove triples until the remainder is three-term-progression-free. -/
lemma pack_triples (S : Finset ℕ) :
    ∃ (F : Finset (Finset ℕ)) (R : Finset ℕ),
      (∀ T ∈ F, (T : Set ℕ).IsAPOfLength 3) ∧
      (F : Set (Finset ℕ)).PairwiseDisjoint id ∧
      (R : Set ℕ).IsAPOfLengthFree 3 ∧ F.biUnion id ∪ R = S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : (S : Set ℕ).IsAPOfLengthFree 3
    · exact ⟨∅, S, by simp, by simp, h, by simp⟩
    unfold Set.IsAPOfLengthFree at h
    push Not at h
    obtain ⟨A, hAS, hAP, _⟩ := h
    have hfin := S.finite_toSet.subset hAS
    let T := hfin.toFinset
    have hcoe : (T : Set ℕ) = A := hfin.coe_toFinset
    have hTS : T ⊆ S := by simpa only [← coe_subset, hcoe] using hAS
    have hTAP : (T : Set ℕ).IsAPOfLength 3 := hcoe ▸ hAP
    have hT : T.Nonempty := by
      by_contra! he
      rw [he, coe_empty] at hTAP
      exact Set.not_isAPOfLength_empty (by decide) hTAP
    obtain ⟨F, R, hF, hd, hR, hcover⟩ := ih (S \ T) (sdiff_ssubset hTS hT)
    refine ⟨insert T F, R, ?_, ?_, hR, ?_⟩
    · simpa only [forall_mem_insert] using And.intro hTAP hF
    · rw [coe_insert]
      apply hd.insert
      intro U hU _
      apply Finset.disjoint_left.mpr
      intro x hxT hxU
      have hx : x ∈ F.biUnion id ∪ R :=
        mem_union_left _ (mem_biUnion.mpr ⟨U, hU, hxU⟩)
      rw [hcover] at hx
      exact (mem_sdiff.mp hx).2 hxT
    · rw [biUnion_insert, union_assoc, hcover]
      exact sup_sdiff_cancel_right hTS

lemma bounded_cards (k N : ℕ) :
    BddAbove {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
  refine ⟨N, ?_⟩
  rintro _ ⟨S, hS, _, rfl⟩
  exact (card_mono hS).trans_eq (Nat.card_Icc 1 N)

lemma extremizer (k N : ℕ) (hk : 3 ≤ k) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  let cards := {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hne : cards.Nonempty := by
    refine ⟨0, ∅, empty_subset _, ?_, rfl⟩
    intro A hA hAP
    have he : A = ∅ := Set.eq_empty_of_subset_empty (by simpa using hA)
    subst A
    exact (Set.not_isAPOfLength_empty (by exact_mod_cast (show 0 < k by omega)) hAP).elim
  obtain ⟨S, hS, hfree, hc⟩ := Nat.sSup_mem hne (bounded_cards k N)
  exact ⟨S, hS, hfree, hc⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31.H2 := by
  intro hthree hpacked k hk hodd
  by_cases h : k = 3
  · subst k
    exact hthree
  have hk5 : 5 ≤ k := by omega
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun j => lt_of_lt_of_le ha (by positivity)
  · intro ε hε
    have hh : 0 < ε / 2 := half_pos hε
    filter_upwards [hthree.eventually (gt_mem_nhds hh), hpacked k hk5 hodd (ε / 2) hh]
      with j hj hFj
    obtain ⟨S, hS, hfree, hcard⟩ := extremizer k (2 ^ j) hk
    obtain ⟨F, R, hF, hd, hR, hcover⟩ := pack_triples S
    have hFS : F.biUnion id ⊆ S := hcover ▸ subset_union_left
    have hRS : R ⊆ S := hcover ▸ subset_union_right
    have hp := hFj F hF hd (hFS.trans hS) (fun A hA => hfree A (hA.trans hFS))
    have hr : R.card ≤ r 3 (2 ^ j) := by
      exact le_csSup (bounded_cards 3 (2 ^ j)) ⟨R, hRS.trans hS, hR, rfl⟩
    have hc : r k (2 ^ j) ≤ (F.biUnion id).card + r 3 (2 ^ j) := by
      rw [← hcard, ← hcover]
      exact (card_union_le _ _).trans (Nat.add_le_add_left hr _)
    change (j : ℝ) * ((r 3 (2 ^ j) : ℝ) / (2 : ℝ) ^ j) < ε / 2 at hj
    calc
      (j : ℝ) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)
          ≤ (j : ℝ) * ((((F.biUnion id).card : ℝ) + r 3 (2 ^ j)) / (2 : ℝ) ^ j) := by
              gcongr
              exact_mod_cast hc
      _ < ε := by rw [add_div, mul_add]; linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1
