import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8

/-! Reduce marked curve capture to transversals of four coordinate-separated boxes. -/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R3

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

private lemma marked_family {S T : Finset ℝ²} {τ η : ℝ}
    (hτ : 0 < τ) (hTS : T ⊆ S) (hT : η * (S.card : ℝ) ≤ T.card)
    (hdeg : ∀ p ∈ T, τ * (S.card : ℝ) ≤
      (((OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset.filter
        (fun L => p ∈ L)).card : ℝ)) :
    ∃ A : Finset (AffineSubspace ℝ ℝ²), (η * τ / 4) * (S.card : ℝ) ^ 2 ≤ A.card ∧
      ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∃ p ∈ T, p ∈ L := by
  let allLines := (OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset
  let A := allLines.filter (fun L => ∃ p ∈ T, p ∈ L)
  have hA (L) (hL : L ∈ A) :
      L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∃ p ∈ T, p ∈ L := by
    obtain ⟨hL, hmark⟩ := mem_filter.mp hL
    exact ⟨((OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).mem_toFinset).mp hL, hmark⟩
  have hPencil (p) (hp : p ∈ T) :
      A.filter (fun L => p ∈ L) = allLines.filter (fun L => p ∈ L) := by
    ext L
    simp only [A, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, p, hp, h.2⟩, h.2⟩⟩
  have hupper : (∑ p ∈ T, (A.filter (fun L => p ∈ L)).card) ≤ 4 * A.card := by
    have hcount : (∑ p ∈ T, (A.filter (fun L => p ∈ L)).card) =
        ∑ L ∈ A, (T.filter (fun p => p ∈ L)).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)).symm
    rw [hcount]
    calc
      ∑ L ∈ A, (T.filter (fun p => p ∈ L)).card
          ≤ ∑ _L ∈ A, 4 := sum_le_sum fun L hL =>
            (card_le_card (filter_subset_filter _ hTS)).trans_eq
              (OMA.R_Erdos101_erdos_101_R1.four_points (hA L hL).1)
      _ = 4 * A.card := by simp [mul_comm]
  have hupperR : (∑ p ∈ T, ((A.filter (fun L => p ∈ L)).card : ℝ)) ≤ 4 * A.card := by
    exact_mod_cast hupper
  have hlower : (η * (S.card : ℝ)) * (τ * (S.card : ℝ)) ≤
      ∑ p ∈ T, ((A.filter (fun L => p ∈ L)).card : ℝ) := by
    calc
      (η * (S.card : ℝ)) * (τ * (S.card : ℝ)) ≤
          (T.card : ℝ) * (τ * (S.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hT (by positivity)
      _ = ∑ _p ∈ T, τ * (S.card : ℝ) := by simp
      _ ≤ ∑ p ∈ T, ((A.filter (fun L => p ∈ L)).card : ℝ) := by
        apply sum_le_sum
        intro p hp
        rw [hPencil p hp]
        exact hdeg p hp
  exact ⟨A, by nlinarith only [hlower.trans hupperR], hA⟩

/-- Extract a dense family with its four intersections in coordinate-separated boxes.
The designated box contains marked points.

For each coordinate, sort the points and assign each equal-coordinate fiber to
the block of its first rank in a partition into at most m blocks of length
ceil(n/m). The five-point exclusion bounds each fiber by four, so each resulting
block has at most ceil(n/m) + 3 points.
A line with two points in the same block can be charged to an unordered pair in
that block, and each pair determines at most one line. For m large in terms of
the input density, deleting the lines charged in either coordinate costs less
than half the family. Pigeonhole on the four boxes and the position of a marked
point, with the intersections ordered by their first coordinate. There are at
most 4 * m^8 choices. Each retained line has nonzero slope. The common order
of its four second-coordinate blocks determines the sign of that slope.
Intersecting the designated box with T preserves its point on every retained line. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ (S T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      δ * (S.card : ℝ) ^ 2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∃ p ∈ T, p ∈ L) →
      ∃ (B : Fin 4 → Finset ℝ²) (k : Fin 4) (σ : ℝ)
        (A' : Finset (AffineSubspace ℝ ℝ²)),
        (σ = 1 ∨ σ = -1) ∧ (∀ i, B i ⊆ S) ∧ B k ⊆ T ∧
        (∀ i j : Fin 4, i < j → ∀ p ∈ B i, ∀ q ∈ B j,
          p 0 < q 0 ∧ σ * p 1 < σ * q 1) ∧
        A' ⊆ A ∧ ε * (S.card : ℝ) ^ 2 ≤ A'.card ∧
        ∀ L ∈ A', ∀ i, ((B i).filter (fun p => p ∈ L)).card = 1

/-- Curve capture on a designated box of a dense family of transversals.
Both coordinate orders are uniform across the four boxes, up to reflecting
the second coordinate. The density is a condition on the whole line family. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Fin 4 → Finset ℝ²) (k : Fin 4) (σ : ℝ)
      (A : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (σ = 1 ∨ σ = -1) → (∀ i, B i ⊆ S) →
      (∀ i j : Fin 4, i < j → ∀ p ∈ B i, ∀ q ∈ B j,
        p 0 < q 0 ∧ σ * p 1 < σ * q 1) →
      ε * (S.card : ℝ) ^ 2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∀ i, ((B i).filter (fun p => p ∈ L)).card = 1) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * (S.card : ℝ) ≤ ((B k).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R8.H2 := by
  intro extract capture τ η hτ hη
  obtain ⟨ε, hε, N₁, hExtract⟩ := extract (η * τ / 4) (by positivity)
  obtain ⟨d, c, hc, N₂, hCapture⟩ := capture ε hε
  refine ⟨d, c, hc, max N₁ N₂, ?_⟩
  intro S T _ _ D hN hTS hFive _ _ _ _ _ hT hD _ hDegrees _ _
  obtain ⟨A, hDense, hA⟩ := marked_family hτ hTS hT (fun p hp =>
    hD.trans (by exact_mod_cast (hDegrees p hp).1))
  obtain ⟨B, k, σ, A', hσ, hBS, hBT, hOrder, hSub, hDense', hBoxes⟩ :=
    hExtract S T A ((le_max_left _ _).trans hN) hTS hFive hDense hA
  obtain ⟨F, hF, hDegree, hZeros⟩ :=
    hCapture S B k σ A' ((le_max_right _ _).trans hN) hFive hσ hBS hOrder hDense'
      (fun L hL => ⟨(hA L (hSub hL)).1, hBoxes L hL⟩)
  refine ⟨F, hF, hDegree, hZeros.trans ?_⟩
  exact_mod_cast card_le_card (filter_subset_filter (fun p => eval (fun i => p i) F = 0) hBT)

end OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R3
