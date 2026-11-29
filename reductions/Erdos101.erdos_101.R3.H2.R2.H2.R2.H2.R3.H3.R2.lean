import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3

/-!
At each point outside the anchors choose two distinct anchor lines through it.
Two points conflict when they choose a common line. Each point has at most two
conflict neighbors because each of its chosen lines contains at most two points
outside the anchors. The four points of a four-point line are pairwise
nonconflicting: the line through any two of them contains all four.

For H1, mark each point independently with probability one half and keep marked
points with no marked conflict neighbor. All four points on a four-point line
survive if they are marked and their at most eight neighbors are unmarked. Thus
some outcome retains at least a 1/4096 fraction of the four-point lines. H2 asks
for the incidence bound in this case, where the chosen anchor lines are distinct
across all retained points.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R2

open EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  ∀ U B : Finset ℝ²,
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ∃ V ⊆ U, ∃ W : ℝ² → Finset (AffineSubspace ℝ ℝ²),
      (∀ p ∈ V, (W p).card = 2 ∧
        ∀ L ∈ W p, p ∈ L ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ line[ℝ, a, b] = L) ∧
      (∀ p ∈ V, ∀ q ∈ V, p ≠ q → Disjoint (W p) (W q)) ∧
      (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤
        4096 * (linesWithPointsFor 4 (V : Set ℝ²)).ncard

def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    T.card ^ 2 ≤ s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard →
    let U := T \ B
    T.card ≤ 2 * U.card →
    3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    4 * B.card < T.card → 3 * T.card ≤ 4 * U.card →
    4 ≤ B.card → 1 ≤ (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
    ∀ V ⊆ U, ∀ W : ℝ² → Finset (AffineSubspace ℝ ℝ²),
      (∀ p ∈ V, (W p).card = 2 ∧
        ∀ L ∈ W p, p ∈ L ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ line[ℝ, a, b] = L) →
      (∀ p ∈ V, ∀ q ∈ V, p ≠ q → Disjoint (W p) (W q)) →
      3 * T.card ^ 2 ≤ (4 * s) * (4096 * (linesWithPointsFor 4 (V : Set ℝ²)).ncard) →
      False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3.H3 := by
  intro thin obstruct s C hs
  obtain ⟨N, hN⟩ := obstruct s C hs
  refine ⟨N, ?_⟩
  intro T B hNT hcap hBT hBcard hgen hclean hdense
  dsimp only
  intro hUsize hUdense hcap2 h4dist h4B h34 hB4 hL1
  obtain ⟨V, hV, W, hW, hdisj, hcount⟩ := thin (T \ B) B hcap2 h4dist
  exact hN T B hNT hcap hBT hBcard hgen hclean hdense hUsize hUdense hcap2 h4dist
    h4B h34 hB4 hL1 V hV W hW hdisj (hUdense.trans (Nat.mul_le_mul_left (4 * s) hcount))

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R2
