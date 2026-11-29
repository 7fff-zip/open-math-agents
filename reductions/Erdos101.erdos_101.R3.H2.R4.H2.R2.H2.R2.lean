import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R2

namespace OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R2

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R4 (four_lines_finite)

/-- Choose two witnessing secants per point. For each of their four endpoints,
at most twice the number of anchors many white points use that endpoint.
Thus pairs sharing an endpoint account for at most eight times the product
of the two set sizes many lines. On every remaining line a random four-coloring
can assign a different prescribed color to each of its four endpoint sets. -/
def H1 : Prop :=
  ∀ W B : Finset ℝ², ∀ M0 M1 A : Finset (AffineSubspace ℝ ℝ²),
    Disjoint M0 M1 →
    (∀ M ∈ M0 ∪ M1,
      (∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) ∧
      (W.filter (fun p => p ∈ M)).card ≤ 2) →
    (∀ p ∈ W, (∃ L ∈ M0, p ∈ L) ∧ (∃ L ∈ M1, p ∈ L)) →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
    ∃ C : Fin 4 → Finset ℝ², (∀ i, C i ⊆ B) ∧ (Pairwise fun i j => Disjoint (C i) (C j)) ∧
    ∃ T ⊆ A, A.card ≤ 8 * B.card * W.card + 4 ^ 16 * T.card ∧
      ∀ L ∈ T, ∃ p : Fin 4 → ℝ², Function.Injective p ∧ ∀ i, p i ∈ W ∧ p i ∈ L ∧
        ∃ a ∈ C i, ∃ b ∈ C i, ∃ c ∈ C i, ∃ d ∈ C i,
          a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
          p i ∈ line[ℝ, a, b] ∧ p i ∈ line[ℝ, c, d]

/-- Transversal incidence bound for four disjoint anchor sets. Count only lines
with four distinct intersections, one generated entirely inside each set. -/
def H2 : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ W B : Finset ℝ²,
    N ≤ W.card → Disjoint W B → NonCollinearFor 5 ((W ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * W.card →
    ∀ C : Fin 4 → Finset ℝ², (∀ i, C i ⊆ B) → (Pairwise fun i j => Disjoint (C i) (C j)) →
    ∀ T : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ T, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
      (∀ L ∈ T, ∃ p : Fin 4 → ℝ², Function.Injective p ∧ ∀ i, p i ∈ W ∧ p i ∈ L ∧
        ∃ a ∈ C i, ∃ b ∈ C i, ∃ c ∈ C i, ∃ d ∈ C i,
          a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
          p i ∈ line[ℝ, a, b] ∧ p i ∈ line[ℝ, c, d]) →
      (T.card : ℝ) < ε * (W.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2.H2 := by
  classical
  intro extract sparse K δ hδ _
  obtain ⟨N, hN⟩ := sparse K (δ / (2 * 4 ^ 16)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_ge ((16 / δ) ^ 2 * (K : ℝ))
  refine ⟨max N m, ?_⟩
  intro W B hsize hdis hnc hB M0 M1 hsep _ hsec hcov
  let A := (four_lines_finite W).toFinset
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) := fun _ h =>
    (Set.Finite.mem_toFinset _).mp h
  obtain ⟨C, hCB, hC, T, hTA, hcount, hcross⟩ :=
    extract W B M0 M1 A hsep hsec hcov hA
  have hT := hN W B ((le_max_left _ _).trans hsize) hdis hnc hB C hCB hC T
    (fun L h => hA L (hTA h)) hcross
  have hs : (m : ℝ) ≤ W.card := by exact_mod_cast (le_max_right N m).trans hsize
  have hb : (B.card : ℝ) ^ 2 ≤ (K : ℝ) * W.card := by exact_mod_cast hB
  have hsq : ((16 / δ) * (B.card : ℝ)) ^ 2 ≤ (W.card : ℝ) ^ 2 := by
    calc _ = (16 / δ) ^ 2 * (B.card : ℝ) ^ 2 := mul_pow _ _ _
         _ ≤ (16 / δ) ^ 2 * ((K : ℝ) * W.card) :=
           mul_le_mul_of_nonneg_left hb (sq_nonneg _)
         _ ≤ _ := by
           rw [← mul_assoc, sq (W.card : ℝ)]
           exact mul_le_mul_of_nonneg_right (hm.trans hs) (by positivity)
  have hlin : (16 / δ) * (B.card : ℝ) ≤ W.card := by nlinarith [Nat.cast_nonneg (α := ℝ) W.card]
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at hlin
  have herr := mul_le_mul_of_nonneg_right hlin (Nat.cast_nonneg (α := ℝ) W.card)
  have hreal : (A.card : ℝ) ≤ 8 * (B.card : ℝ) * W.card + 4 ^ 16 * T.card := by
    exact_mod_cast hcount
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite W)]
  change (A.card : ℝ) < _
  nlinarith

end OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R2
