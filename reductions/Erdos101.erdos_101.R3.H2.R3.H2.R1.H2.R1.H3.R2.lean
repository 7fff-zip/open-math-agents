import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1

/-!
# Anchor-pencil counting of anchor-disjoint triangles (`Erdos101.R3.H2.R3.H2.R1.H2.R1.H3.R2`)

The step asks, for every `c > 0`, that `c` times the number of anchor-disjoint four-point triangles
of `T` (all three sides four-point lines avoiding `B`, with pairwise disjoint anchor sets on each
side, generic directions) stays below `|T| ^ 3`. We split by the size of the anchor set.

`H1` (anchor-pencil triangle bound, a counting lemma about the hypotheses only): with no five
collinear points, `B ⊆ T` and the anchor map `W`, the counted triangles number at most
`|B| ^ 2 * |T| ^ 2 / 12`.
Sketch: call a four-point line good when it avoids `B` and the anchor sets of its four points are
pairwise disjoint. A good line sees sixteen anchors (each point of it lies on a line through two of
its own anchors). A line through two anchors carries at most two points of `T \ B` (with the two
anchors, three of them would give five collinear points), and a point of `T` lies on at most
`|T| / 3` four-point lines. Double counting lines against anchors gives `24 * #good ≤ |B| ^ 2 |T|`.
Every counted triangle has its three sides good, and a good side with a third point determines the
triangle: `3 * #triangles ≤ 6 * #good * |T|`.

`H2` (the core, for large anchor sets): the step with the extra premise `12 |T| ≤ c |B| ^ 2`.

`main`: when `c |B| ^ 2 < 12 |T|`, `H1` gives `12 c #triangles ≤ c |B| ^ 2 |T| ^ 2 < 12 |T| ^ 3`.
Otherwise `H2` applies.
-/

-- Credit: @usjpin

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R2

open EuclideanGeometry
open scoped Classical

/-- Anchor-pencil bound for anchor-disjoint four-point triangles. -/
def H1 : Prop :=
  ∀ (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²),
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T →
    (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
      W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
    12 * ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1 ∧ x 0 - x 1 ≠ y 0 - y 1) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
        (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
          p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).card ≤
      B.card ^ 2 * T.card ^ 2

/-- The step for large anchor sets, `12 |T| ≤ c |B| ^ 2`. -/
def H2 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      12 * T.card ≤ c * B.card ^ 2 →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        c * ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1 ∧ x 0 - x 1 ≠ y 0 - y 1) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).card <
          T.card ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1.H3 := by
  intro h1 h2 c C hc
  obtain ⟨K, N, hN⟩ := h2 c C hc
  refine ⟨K, max N 1, ?_⟩
  intro T B hNT hT5 hB hBC hK W hW
  by_cases hsmall : c * B.card ^ 2 < 12 * T.card
  · have hcount := h1 T B W hT5 hB hW
    have hT1 : 1 ≤ T.card := le_trans (le_max_right N 1) hNT
    generalize ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1 ∧ x 0 - x 1 ≠ y 0 - y 1) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
        (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
          p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).card = D at hcount ⊢
    have e1 : c * (12 * D) ≤ c * (B.card ^ 2 * T.card ^ 2) := Nat.mul_le_mul_left c hcount
    have e2 : c * B.card ^ 2 * T.card ^ 2 < 12 * T.card * T.card ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hsmall (pow_pos (by omega) 2)
    have e3 : 12 * (c * D) < 12 * T.card ^ 3 := by
      calc 12 * (c * D) = c * (12 * D) := by ring
        _ ≤ c * (B.card ^ 2 * T.card ^ 2) := e1
        _ = c * B.card ^ 2 * T.card ^ 2 := by ring
        _ < 12 * T.card * T.card ^ 2 := e2
        _ = 12 * T.card ^ 3 := by ring
    linarith
  · exact hN T B (le_trans (le_max_left N 1) hNT) hT5 hB hBC (not_lt.mp hsmall) hK W hW

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R2
