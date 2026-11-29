import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R1

namespace OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Extract four horizontally ordered blocks and quadratically many lines crossing all
four, with the designated block drawn from the marked points. To obtain the blocks,
partition by first-coordinate quantiles. A line visiting a block twice is charged
to a pair within that block. There are at most four points tied at any cut.
Pigeonhole the surviving lines by their four blocks and the marked position. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ,
    ∀ S T : Finset ℝ², M ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      τ * (S.card : ℝ) ≤ (T.card : ℝ) →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * (S.card : ℝ) ≤ (A.card : ℝ) ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ Q : Fin 4 → Finset ℝ², ∃ j : Fin 4, (∀ i, Q i ⊆ S) ∧ Q j ⊆ T ∧
        (∀ i k, i < k → ∀ p ∈ Q i, ∀ q ∈ Q k, p 0 < q 0) ∧
        ∃ D : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ)^2 ≤ (D.card : ℝ) ∧
          ∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∀ i, ∃ p ∈ Q i, p ∈ L

/-- In the ordered four-block incidence problem, only a total transversal count
is assumed. Capture points in the designated block. The anchors and their common
neighborhood are allowed anywhere in the ambient configuration. -/
def H2 : Prop :=
  ∀ η δ : ℝ, 0 < η → 0 < δ → ∃ e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ B W : Finset ℝ², B ⊆ S → B.card = 6 → W ⊆ S → Disjoint B W →
        NonCollinearFor 4 (B : Set ℝ²) →
        (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ 2 →
          (∀ a ∈ B, eval (fun i => a i) F = 0) → F = 0) →
        δ * (S.card : ℝ) ≤ (W.card : ℝ) →
        (∀ a ∈ B, ∀ w ∈ W, a ≠ w ∧ line[ℝ, a, w] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ∀ Q : Fin 4 → Finset ℝ², (∀ i, Q i ⊆ S) →
          (∀ i k, i < k → ∀ p ∈ Q i, ∀ q ∈ Q k, p 0 < q 0) →
          ∀ D : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ)^2 ≤ (D.card : ℝ) →
            (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∀ i, ∃ p ∈ Q i, p ∈ L) →
            ∀ j, ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ e ∧
              c * (S.card : ℝ) ≤ ((Q j).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1.H2 := by
  intro extract capture τ δ hτ hδ
  obtain ⟨η, hη, M, blocks⟩ := extract τ hτ
  obtain ⟨e, c, hc, N, curve⟩ := capture η δ hη hδ
  refine ⟨e, c, hc, max M N, ?_⟩
  intro S T hsize hTS hnc hT hstars B W hBT hB hWS hdisj hfour hquad hW hlines
  obtain ⟨Q, j, hQ, hj, hord, D, hD, hcross⟩ :=
    blocks S T ((le_max_left _ _).trans hsize) hTS hnc hT hstars
  obtain ⟨F, hF, hdeg, hcount⟩ :=
    curve S ((le_max_right _ _).trans hsize) hnc B W (hBT.trans hTS) hB hWS
      hdisj hfour hquad hW hlines Q hQ hord D hD hcross j
  refine ⟨F, hF, hdeg, hcount.trans ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter
    (fun p : ℝ² => eval (fun i => p i) F = 0) hj)

end OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1_H2_R2
