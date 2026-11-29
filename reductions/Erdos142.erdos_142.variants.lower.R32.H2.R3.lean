import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R3

open Erdos142 Filter Real

/-- At each fixed inverse-logarithmic density, disjoint three-term progressions
cover at least three quarters of the set. A maximal packing leaves a
three-term-progression-free remainder, to which quantitative Roth applies. -/
def H1 : Prop :=
  ∀ p : ℝ, 0 < p → ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    (N : ℝ) / log (N : ℝ) ^ p < A.card →
    ∃ F : Finset (Finset ℕ), F.biUnion id ⊆ A ∧
      (∀ T ∈ F, (T : Set ℕ).IsAPOfLength 3) ∧
      (F : Set (Finset ℕ)).Pairwise Disjoint ∧ A.card ≤ 4 * F.card

/-- A packing of disjoint arithmetic triples above the stated size forces
a long progression among the vertices of the packing. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 3 ≤ k → ¬ 5 ∣ k → ∀ᶠ N : ℕ in atTop,
    ∀ F : Finset (Finset ℕ), F.biUnion id ⊆ Finset.Icc 1 N →
      (∀ T ∈ F, (T : Set ℕ).IsAPOfLength 3) →
      (F : Set (Finset ℕ)).Pairwise Disjoint →
      (N : ℝ) / log (N : ℝ) ^ (1 + ε) < 4 * (F.card : ℝ) →
      ∃ P : Set ℕ, P ⊆ (F.biUnion id : Set ℕ) ∧ P.IsAPOfLength k

lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  let c : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprogression
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprogression)).elim
  have hbound : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32.H2 := by
  intro pack force
  obtain ⟨ε, hε, hforce⟩ := force
  refine ⟨ε, hε, ?_⟩
  intro k hk hdiv
  filter_upwards [pack (1 + ε) (by linarith), hforce k hk hdiv] with N hp hf
  obtain ⟨A, hA, hfree, hcard⟩ := extremizer (by omega : 1 < k) N
  rw [← hcard]
  by_contra! hlarge
  obtain ⟨F, hsub, htriples, hdisj, hmany⟩ := hp A hA hlarge
  have hm : (A.card : ℝ) ≤ 4 * (F.card : ℝ) := by exact_mod_cast hmany
  obtain ⟨P, hP, hlen⟩ := hf F (hsub.trans hA) htriples hdisj (hlarge.trans_le hm)
  have hle := hfree P (hP.trans (show (F.biUnion id : Set ℕ) ⊆ A from hsub)) hlen
  have : k ≤ 1 := by exact_mod_cast hle
  omega

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R3
