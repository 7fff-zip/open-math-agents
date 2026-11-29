import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4

/-!
A maximal disjoint family of three-term progressions leaves a three-term-free remainder.
Packing four-term-free extremizers into separated intervals converts their densities into
reciprocal mass, to which the two bounds apply.
-/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R1

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- Uniform reciprocal bound for the remainder after packing three-term progressions. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) →
    (S : Set ℕ).IsAPOfLengthFree 3 → ∑ x ∈ S, (x : ℝ)⁻¹ ≤ C

/-- Bound the reciprocal sum of just the first terms of disjoint three-term progressions
whose union contains no four-term progression. Only steps below one eighth of the
start occur inside the separated intervals. Each pair records the start and step. -/
def H2 : Prop :=
  let T (p : ℕ × ℕ) : Finset ℕ := {p.1, p.1 + p.2, p.1 + 2 * p.2}
  ∃ D : ℝ, ∀ P : Finset (ℕ × ℕ), (∀ p ∈ P, 8 * p.2 < p.1 ∧ 0 < p.2) →
    (P : Set (ℕ × ℕ)).PairwiseDisjoint T →
    ((P.biUnion T : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 →
    ∑ p ∈ P, (p.1 : ℝ)⁻¹ ≤ D

/-- Greedily remove triples. The three-term-free remainder costs at most C,
and each removed triple costs at most three times the reciprocal of its start. -/
lemma pack (C : ℝ)
    (hC : ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) →
      (S : Set ℕ).IsAPOfLengthFree 3 → ∑ x ∈ S, (x : ℝ)⁻¹ ≤ C)
    (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x) :
    let T (p : ℕ × ℕ) : Finset ℕ := {p.1, p.1 + p.2, p.1 + 2 * p.2}
    ∃ P : Finset (ℕ × ℕ), (∀ p ∈ P, 0 < p.1 ∧ 0 < p.2) ∧
      (P : Set (ℕ × ℕ)).PairwiseDisjoint T ∧ (∀ p ∈ P, T p ⊆ S) ∧
      ∑ x ∈ S, (x : ℝ)⁻¹ ≤ C + 3 * ∑ p ∈ P, (p.1 : ℝ)⁻¹ := by
  classical
  dsimp only
  let T (p : ℕ × ℕ) : Finset ℕ := {p.1, p.1 + p.2, p.1 + 2 * p.2}
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hf : (S : Set ℕ).IsAPOfLengthFree 3
    · exact ⟨∅, by simp, by simp, by simp, by simpa using hC S hpos hf⟩
    obtain ⟨a, d, hd, hall⟩ := Classical.not_not.mp
      (fun hn ↦ hf ((apFree_iff (A := (S : Set ℕ)) (k := 3) (by decide)).mpr hn))
    have ha : a ∈ S := by simpa using hall 0 (by decide)
    have hb : a + d ∈ S := by simpa using hall 1 (by decide)
    have hc : a + 2 * d ∈ S := hall 2 (by decide)
    let t := T (a, d)
    have hat : a ∈ t := by simp [t, T]
    have ht : t ⊆ S := by
      intro x hx
      simp only [t, T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    obtain ⟨P, hp, hdis, hsub, hsum⟩ :=
      ih (S \ t) (Finset.sdiff_ssubset ht ⟨a, hat⟩)
        (fun x hx ↦ hpos x (Finset.mem_sdiff.mp hx).1)
    have hnew : (a, d) ∉ P := fun h ↦
      (Finset.mem_sdiff.mp (hsub _ h hat)).2 hat
    refine ⟨insert (a, d) P, ?_, ?_, ?_, ?_⟩
    · simpa only [Finset.forall_mem_insert] using And.intro ⟨hpos a ha, hd⟩ hp
    · rw [Finset.coe_insert]
      apply hdis.insert
      intro p hp' _
      exact Finset.disjoint_left.mpr fun x hx hx' ↦ (Finset.mem_sdiff.mp (hsub p hp' hx')).2 hx
    · rw [Finset.forall_mem_insert]
      exact ⟨ht, fun p hp' ↦ (hsub p hp').trans Finset.sdiff_subset⟩
    · have haR : 0 < (a : ℝ) := by exact_mod_cast hpos a ha
      have hmass : ∑ x ∈ t, (x : ℝ)⁻¹ ≤ 3 * (a : ℝ)⁻¹ := by
        have h1 : a ∉ ({a + d, a + 2 * d} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have h2 : a + d ∉ ({a + 2 * d} : Finset ℕ) := by
          simp only [Finset.mem_singleton]; omega
        change (∑ x ∈ ({a, a + d, a + 2 * d} : Finset ℕ), (x : ℝ)⁻¹) ≤ _
        rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
        have hbR : (a : ℝ) ≤ ((a + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right a d
        have hcR : (a : ℝ) ≤ ((a + 2 * d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right a (2 * d)
        linarith only [inv_anti₀ haR hbR, inv_anti₀ haR hcR]
      rw [Finset.sum_insert hnew]
      have he := Finset.sum_sdiff ht (f := fun x : ℕ ↦ (x : ℝ)⁻¹)
      linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4.H1 := by
  classical
  rintro ⟨C, hC⟩ ⟨D, hD⟩
  choose B hB hf hcard using fun j : ℕ ↦ exists_maximizer (k := 4) (by decide) (4 ^ j)
  apply summable_of_sum_range_le (c := 5 * (C + 3 * D)) (fun j ↦ by positivity)
  intro n
  let I := Finset.range n
  let U (j : ℕ) := (B j).map (addLeftEmbedding (4 * 4 ^ j))
  let S := I.biUnion U
  have locate {x : ℕ} (hx : x ∈ S) : ∃ j : ℕ, 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j := by
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
    exact ⟨j, mem_shiftBlock_bounds (hB j) hxj⟩
  have hpos : ∀ x ∈ S, 0 < x := by
    intro x hx
    obtain ⟨_, hlo, _⟩ := locate hx
    exact Nat.zero_lt_of_lt hlo
  obtain ⟨P, hp, hdis, hsub, hsum⟩ := pack C hC S hpos
  have hfree := shifted_blocks_free (k := 4) (by decide) I B hB hf
  have hshort : ∀ p ∈ P, 8 * p.2 < p.1 ∧ 0 < p.2 := by
    rintro ⟨a, d⟩ hp'
    obtain ⟨i, hi⟩ := locate (hsub (a, d) hp' (by simp : a ∈ ({a, a + d, a + 2 * d} : Finset ℕ)))
    obtain ⟨j, hj⟩ := locate (hsub (a, d) hp' (by simp : a + d ∈ ({a, a + d, a + 2 * d} : Finset ℕ)))
    obtain ⟨k, hk⟩ := locate (hsub (a, d) hp' (by simp : a + 2 * d ∈ ({a, a + d, a + 2 * d} : Finset ℕ)))
    obtain ⟨rfl, rfl⟩ := block_indices_of_midpoint (by omega) (by omega) (by omega) hi hj hk
    exact ⟨by dsimp; omega, (hp _ hp').2⟩
  have hstarts := hD P hshort hdis (fun A hA ↦ hfree A (hA.trans (by
    intro x hx
    obtain ⟨p, hp', hx'⟩ := Finset.mem_biUnion.mp hx
    exact hsub p hp' hx')))
  have hlower : (∑ j ∈ I, (r 4 (4 ^ j) : ℝ) / (4 : ℝ) ^ j) / 5 ≤
      ∑ x ∈ S, (x : ℝ)⁻¹ := by
    rw [Finset.sum_div, Finset.sum_biUnion (shiftBlocks_pairwiseDisjoint I B hB)]
    apply Finset.sum_le_sum
    intro j _
    rw [hcard, div_div, mul_comm _ (5 : ℝ)]
    exact shiftBlock_reciprocal_lower (hB j)
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R1
