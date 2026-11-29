import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R1

/-! A projective normalization of anchor-generated four-point lines. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R2

open EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R5

/- Send a marked four-point line to infinity. Its four points are the only
lost points, and each costs at most one pencil of lines. No anchor lies on
the marked line. A linear coordinate change sends three of the resulting
directions to the kernels of x, y and x-y. -/
def H1 : Prop :=
  let generated := fun (B : Finset ℝ²) (q : ℝ²) =>
    ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, a ≠ b ∧ c ≠ d ∧
      line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ q ∈ line[ℝ,a,b] ∧ q ∈ line[ℝ,c,d]
  ∀ (G B : Finset ℝ²), Disjoint G B →
    NonCollinearFor 5 ((G ∪ B : Finset ℝ²) : Set ℝ²) →
    (∀ q ∈ G, generated B q) →
    ∀ (A : Finset (AffineSubspace ℝ ℝ²)), (∀ L ∈ A, L ∈ linesWithPointsFor 4 (G : Set ℝ²)) →
    ∀ L ∈ A, ∀ s : ℝ, (∀ q ∈ G, q ∈ L → s ≤ ((A.filter (fun M => q ∈ M)).card : ℝ)) →
    ∃ V Q : Finset ℝ², V.card ≤ G.card ∧ Q.card ≤ B.card ∧ Disjoint V Q ∧
      NonCollinearFor 5 ((V ∪ Q : Finset ℝ²) : Set ℝ²) ∧ (∀ q ∈ V, generated Q q) ∧
      A.card ≤ (linesWithPointsFor 4 (V : Set ℝ²)).ncard + 4 * G.card ∧
      ∀ f ∈ ([fun p : ℝ² => p 0, fun p => p 1, fun p => p 0 - p 1] : List (ℝ² → ℝ)),
        s - 1 ≤ (((V.image f).filter (fun t => (V.filter (fun p => f p = t)).card = 3)).card : ℝ)

/- Sparsity in an affine chart with linearly many three-point fibers in
each of three fixed directions. The original four colors and minimum
degrees play no role in this statement. -/
def H2 : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ V Q : Finset ℝ²,
    V.card ≤ n → Q.card ^ 2 ≤ K * n → Disjoint V Q →
    NonCollinearFor 5 ((V ∪ Q : Finset ℝ²) : Set ℝ²) →
    (∀ q ∈ V, ∃ a ∈ Q, ∃ b ∈ Q, ∃ c ∈ Q, ∃ d ∈ Q, a ≠ b ∧ c ≠ d ∧
      line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ q ∈ line[ℝ,a,b] ∧ q ∈ line[ℝ,c,d]) →
    (∀ f ∈ ([fun p : ℝ² => p 0, fun p => p 1, fun p => p 0 - p 1] : List (ℝ² → ℝ)),
      ε * n ≤ (((V.image f).filter (fun t => (V.filter (fun p => f p = t)).card = 3)).card : ℝ)) →
    ((linesWithPointsFor 4 (V : Set ℝ²)).ncard : ℝ) < ε * (n : ℝ) ^ 2

lemma rainbow_cover {U : Finset ℝ²} {W : Fin 4 → Finset ℝ²}
    (sub : ∀ i, W i ⊆ U) (dis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    {L : AffineSubspace ℝ ℝ²} (four : L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (hits : ∀ i, ∃ q ∈ W i, q ∈ L) :
    U.filter (fun q => q ∈ L) ⊆ univ.biUnion W := by
  choose p hp hl using hits
  have inj : Function.Injective p := by
    intro i j he
    by_contra hn
    exact disjoint_left.mp (dis i j hn) (hp i) (he ▸ hp j)
  have inc : univ.image p ⊆ U.filter (fun q => q ∈ L) := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hq
    exact mem_filter.mpr ⟨sub i (hp i), hl i⟩
  have eq := eq_of_subset_of_card_le inc (by
    rw [four_points four, card_image_of_injective _ inj]
    decide)
  intro q hq
  rw [← eq] at hq
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
  exact mem_biUnion.mpr ⟨i, hi, hp i⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1.H2 := by
  intro chart sparse K δ hd
  obtain ⟨N, bound⟩ := sparse K (δ / 2) (by positivity)
  obtain ⟨M, hm⟩ := exists_nat_gt (8 / δ)
  refine ⟨max N M, ?_⟩
  intro U hn P _ dup nc budget _ W sub dis gen A lines deg
  have hm' : (8 : ℝ) / δ < U.card :=
    hm.trans_le (by exact_mod_cast (le_max_right N M).trans hn)
  have large := (div_lt_iff₀ hd).mp hm'
  have un : (0 : ℝ) < U.card := by
    exact (div_pos (by norm_num : (0 : ℝ) < 8) hd).trans hm'
  by_cases ha : A.Nonempty
  · obtain ⟨L, hL⟩ := ha
    let G := univ.biUnion W
    let B := univ.biUnion P
    have gu : G ⊆ U := by
      intro q hq
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hq
      exact sub i hi
    have gb : Disjoint G B := by
      apply disjoint_left.mpr
      intro q hq hb
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hb
      exact disjoint_left.mp (dup i) (gu hq) hi
    have nc' : NonCollinearFor 5 ((G ∪ B : Finset ℝ²) : Set ℝ²) := by
      intro Z hz
      exact nc Z (hz.trans (by exact_mod_cast union_subset_union_left (t := B) gu))
    have gen' : ∀ q ∈ G, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, a ≠ b ∧ c ≠ d ∧
        line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ q ∈ line[ℝ,a,b] ∧ q ∈ line[ℝ,c,d] := by
      intro q hq
      obtain ⟨i, hi, hqi⟩ := mem_biUnion.mp hq
      obtain ⟨a, aP, b, bP, c, cP, d, dP, ab, _, _, _, _, cd, rest⟩ := gen i q hqi
      have inc : P i ⊆ B := fun _ h => mem_biUnion.mpr ⟨i, hi, h⟩
      exact ⟨a, inc aP, b, inc bP, c, inc cP, d, inc dP, ab, cd, rest⟩
    have four : ∀ T ∈ A, T ∈ linesWithPointsFor 4 (G : Set ℝ²) := by
      intro T hT
      obtain ⟨h4, hits⟩ := lines T hT
      exact line_mem_four_of_subset gu h4 (rainbow_cover sub dis h4 hits)
    obtain ⟨V, Q, vg, qb, vq, ncv, gv, loss, fibers⟩ :=
      chart G B gb nc' gen' A four L hL (δ * U.card) (by
        intro q hq _
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hq
        exact deg i q hi)
    have gc := card_le_card gu
    have bs : B.card ≤ ∑ i, (P i).card := card_biUnion_le
    have small := bound U.card ((le_max_left N M).trans hn) V Q (vg.trans gc)
      ((Nat.pow_le_pow_left (qb.trans bs) 2).trans budget) vq ncv gv (by
        intro f hf
        exact le_trans (by linarith) (fibers f hf))
    have loss' : (A.card : ℝ) ≤ (linesWithPointsFor 4 (V : Set ℝ²)).ncard + 4 * (U.card : ℝ) := by
      exact_mod_cast (loss.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 gc) _))
    nlinarith [mul_pos (sub_pos.mpr large) un]
  · rw [not_nonempty_iff_eq_empty.mp ha]
    simp only [card_empty, Nat.cast_zero]
    positivity

end OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R2
