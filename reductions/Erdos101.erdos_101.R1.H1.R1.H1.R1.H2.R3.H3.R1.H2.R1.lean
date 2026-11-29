import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1

-- Uses note #301540 for the minimum-degree counting argument behind the first step.

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Extract three color classes in disjoint strips, retaining a dense triple family.
Use an injective linear projection and divide its ordered ranks into small buckets.
Each pair of vertices of different colors determines at most one triple. Hence triples
with two vertices in the same bucket account for only a small part of the family.
Among the remaining triples, some choice of three buckets retains positive density. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ,
  ∀ W₁ W₂ W₃ : Finset ℝ²,
    Disjoint W₁ W₂ → Disjoint W₁ W₃ → Disjoint W₂ W₃ →
    M ≤ (W₁ ∪ W₂ ∪ W₃).card →
    ∀ U : Finset (ℝ² × ℝ² × ℝ²), U.Nonempty →
      (∀ e ∈ U, e.1 ∈ W₁ ∧ e.2.1 ∈ W₂ ∧ e.2.2 ∈ W₃ ∧
        e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
      (U : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
      (∀ e ∈ U, ∀ p ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²),
        τ * (W₁ ∪ W₂ ∪ W₃).card ≤
          (U.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card) →
      ∃ A B C : Finset ℝ², A ⊆ W₁ ∧ B ⊆ W₂ ∧ C ⊆ W₃ ∧
        η * (W₁ ∪ W₂ ∪ W₃).card ≤ (A ∪ B ∪ C).card ∧
        ∃ V ⊆ U, η * ((A ∪ B ∪ C).card : ℝ)^2 ≤ V.card ∧
          (∀ e ∈ V, e.1 ∈ A ∧ e.2.1 ∈ B ∧ e.2.2 ∈ C) ∧
          ∃ (f : ℝ² →ₗ[ℝ] ℝ) (lo hi : Fin 3 → ℝ),
            (∀ i j, i ≠ j → hi i < lo j ∨ hi j < lo i) ∧
            (∀ p ∈ A, lo 0 ≤ f p ∧ f p ≤ hi 0) ∧
            (∀ p ∈ B, lo 1 ≤ f p ∧ f p ≤ hi 1) ∧
            (∀ p ∈ C, lo 2 ≤ f p ∧ f p ≤ hi 2)

/-- The inverse incidence assertion for a dense triple family in three disjoint strips. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ A B C : Finset ℝ²,
    N ≤ (A ∪ B ∪ C).card →
    NonCollinearFor 5 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) →
    ∀ (f : ℝ² →ₗ[ℝ] ℝ) (lo hi : Fin 3 → ℝ),
      (∀ i j, i ≠ j → hi i < lo j ∨ hi j < lo i) →
      (∀ p ∈ A, lo 0 ≤ f p ∧ f p ≤ hi 0) →
      (∀ p ∈ B, lo 1 ≤ f p ∧ f p ≤ hi 1) →
      (∀ p ∈ C, lo 2 ≤ f p ∧ f p ≤ hi 2) →
      ∀ V : Finset (ℝ² × ℝ² × ℝ²), η * ((A ∪ B ∪ C).card : ℝ)^2 ≤ V.card →
        (∀ e ∈ V, e.1 ∈ A ∧ e.2.1 ∈ B ∧ e.2.2 ∈ C ∧
          e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
        (V : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * ((A ∪ B ∪ C).card : ℝ) ≤
            ((A ∪ B ∪ C).filter fun p => eval (fun i => p i) F = 0).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1.H2 := by
  intro extract inverse τ hτ
  obtain ⟨η, hη, M, extractStrips⟩ := extract τ hτ
  obtain ⟨d, c, hc, N, findCurve⟩ := inverse η hη
  obtain ⟨K, hK⟩ := exists_nat_ge ((N : ℝ) / η)
  refine ⟨d, c * η, mul_pos hc hη, max M K, ?_⟩
  intro W₁ W₂ W₃ h₁₂ h₁₃ h₂₃ hn hcol U hU hvertices hline hdegree
  obtain ⟨A, B, C, hA, hB, hC, hsize, V, hVU, hdense, hV, f, lo, hi, hstrips,
    hbandA, hbandB, hbandC⟩ :=
    extractStrips W₁ W₂ W₃ h₁₂ h₁₃ h₂₃ ((le_max_left M K).trans hn)
      U hU hvertices hline hdegree
  have hsubset : A ∪ B ∪ C ⊆ W₁ ∪ W₂ ∪ W₃ :=
    Finset.union_subset_union (Finset.union_subset_union hA hB) hC
  have hKcard : (K : ℝ) ≤ (W₁ ∪ W₂ ∪ W₃).card := by
    exact_mod_cast (le_max_right M K).trans hn
  have hNreal : (N : ℝ) ≤ (A ∪ B ∪ C).card :=
    ((div_le_iff₀ hη).mp (hK.trans hKcard)).trans (by simpa only [mul_comm] using hsize)
  have hN : N ≤ (A ∪ B ∪ C).card := by exact_mod_cast hNreal
  obtain ⟨F, hF, hdeg, hroots⟩ :=
    findCurve A B C hN (hcol.subset (by simpa only [Finset.coe_subset] using hsubset))
      f lo hi hstrips hbandA hbandB hbandC V hdense (by
        intro e he
        obtain ⟨ha, hb, hc'⟩ := hV e he
        exact ⟨ha, hb, hc', (hvertices e (hVU he)).2.2.2⟩) (hline.mono hVU)
  refine ⟨F, hF, hdeg, ?_⟩
  rw [mul_assoc]
  refine ((mul_le_mul_of_nonneg_left hsize hc.le).trans hroots).trans ?_
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsubset)

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1_H2_R1
