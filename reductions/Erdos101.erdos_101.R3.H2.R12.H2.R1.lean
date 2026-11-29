import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12

/-! Reduce the four-point line count to common secants of four point sets, each
seen from two fixed centers along four-point lines avoiding the anchors. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R12 (four_points line_through)

/-- Extraction in a linear four-uniform hypergraph. After four-coloring, retain many
blocks meeting every color. Every retained vertex of color i sees two fixed centers
on different blocks avoiding B.

For the counting argument, discard blocks meeting B, then discard blocks incident to
a vertex of low degree in the remaining family. Each vertex of a surviving block has
linearly many possible centers in the family before the low-degree deletion. Average
over eight distinct centers and a coloring of the vertices. -/
def H1 : Prop :=
  ∀ d C : ℕ, 0 < d → ∃ k : ℕ, 0 < k ∧ ∃ N : ℕ,
    ∀ (α β : Type) [DecidableEq α] (P B : Finset α) (E : Finset β) (v : β → Finset α),
      N ≤ P.card → B ⊆ P → B.card ^ 2 ≤ C * P.card →
      (∀ e ∈ E, v e ⊆ P ∧ (v e).card = 4) →
      (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (v e ∩ v f).card ≤ 1) →
      P.card ^ 2 ≤ d * E.card →
      ∃ u : (Fin 4 × Bool) ↪ α, ∃ U : Fin 4 → Finset α,
        (∀ t, u t ∈ P \ B) ∧ (∀ i, U i ⊆ P \ B) ∧
        Pairwise (fun i j => Disjoint (U i) (U j)) ∧
        (∀ i, ∀ p ∈ U i, ∃ m : Bool → β, m false ≠ m true ∧
          ∀ j, m j ∈ E ∧ Disjoint (v (m j)) B ∧
            u (i, j) ≠ p ∧ u (i, j) ∈ v (m j) ∧ p ∈ v (m j)) ∧
        ∃ G ⊆ E, P.card ^ 2 ≤ k * G.card ∧
          ∀ e ∈ G, ∀ i, ∃ p ∈ U i, p ∈ v e

/-- Common secants of four disjoint point sets. Each color lies at intersections
of rich lines from its own pair of fixed centers. The two secant sets are formed
from colors zero and one, and from colors two and three, respectively. -/
def H2 : Prop :=
  ∀ k C : ℕ, 0 < k → ∃ N : ℕ, ∀ T B : Finset ℝ²,
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ∀ (u : (Fin 4 × Bool) ↪ ℝ²) (U : Fin 4 → Finset ℝ²),
      (∀ t, u t ∈ T \ B) → (∀ i, U i ⊆ T \ B) →
      Pairwise (fun i j => Disjoint (U i) (U j)) →
      (∀ i, ∀ p ∈ U i,
        line[ℝ, u (i, false), p] ≠ line[ℝ, u (i, true), p] ∧
        ∀ j, line[ℝ, u (i, j), p] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
          ∀ b ∈ B, b ∉ line[ℝ, u (i, j), p]) →
      k * ((Finset.image₂ (fun p q => line[ℝ, p, q]) (U 0) (U 1)) ∩
        (Finset.image₂ (fun p q => line[ℝ, p, q]) (U 2) (U 3))).card < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R12.H2 := by
  intro extract bound s C hs c _
  obtain ⟨k, hk, N₁, takeColors⟩ := extract (2 * s) C (by positivity)
  obtain ⟨N₂, secants⟩ := bound k C hk
  refine ⟨max 1 (max N₁ N₂), ?_⟩
  intro T B W D A hN h5 hBT hB hgen hA _ _ hpack _ _ _ _ _ _ _
  have hlarge := (le_max_right 1 (max N₁ N₂)).trans hN
  by_cases hsix : s ≤ 6
  · have hn : 0 < T.card := (le_max_left 1 (max N₁ N₂)).trans hN
    calc
      2 * s * A.card ≤ 12 * A.card := Nat.mul_le_mul_right _ (by omega)
      _ ≤ T.card * (T.card - 1) := hpack
      _ < T.card ^ 2 := by
        rw [sq]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hn
  by_contra! hdense
  let v := fun L : AffineSubspace ℝ ℝ² => T.filter (fun p => p ∈ L)
  have hlin : ∀ L ∈ A, ∀ M ∈ A, L ≠ M → (v L ∩ v M).card ≤ 1 := by
    intro L hL M hM hLM
    apply Finset.card_le_one.mpr
    intro p hp q hq
    by_contra hpq
    obtain ⟨hpL, hpM⟩ := Finset.mem_inter.mp hp
    obtain ⟨hqL, hqM⟩ := Finset.mem_inter.mp hq
    have heL := line_through (hA L hL) (Finset.mem_filter.mp hpL).2
      (Finset.mem_filter.mp hqL).2 hpq
    have heM := line_through (hA M hM) (Finset.mem_filter.mp hpM).2
      (Finset.mem_filter.mp hqM).2 hpq
    exact hLM (heL.symm.trans heM)
  obtain ⟨u, U, hu, hU, hdisj, hrays, G, hGA, hGsize, hcolors⟩ :=
    takeColors _ _ T B A v ((le_max_left N₁ N₂).trans hlarge) hBT hB
      (fun L hL => ⟨Finset.filter_subset _ _, four_points (hA L hL)⟩) hlin hdense
  have hsmall := secants T B ((le_max_right N₁ N₂).trans hlarge) h5 hBT hB hgen u U
    hu hU hdisj (by
      intro i p hp
      obtain ⟨m, hne, hm⟩ := hrays i p hp
      have he (j : Bool) : line[ℝ, u (i, j), p] = m j := by
        obtain ⟨hA', _, hnp, hcenter, hpoint⟩ := hm j
        exact line_through (hA _ hA') (Finset.mem_filter.mp hcenter).2
          (Finset.mem_filter.mp hpoint).2 hnp
      refine ⟨by simpa only [he] using hne, ?_⟩
      intro j
      rw [he]
      refine ⟨hA _ (hm j).1, ?_⟩
      intro b hb hbL
      exact Finset.disjoint_left.mp (hm j).2.1 (Finset.mem_filter.mpr ⟨hBT hb, hbL⟩) hb)
  have hpair {L} (hL : L ∈ G) {i j : Fin 4} (hij : i ≠ j) :
      L ∈ Finset.image₂ (fun p q => line[ℝ, p, q]) (U i) (U j) := by
    obtain ⟨p, hp, hpL⟩ := hcolors L hL i
    obtain ⟨q, hq, hqL⟩ := hcolors L hL j
    have hpq : p ≠ q := fun he => Finset.disjoint_left.mp (hdisj hij) (he ▸ hp) hq
    exact Finset.mem_image₂.mpr ⟨p, hp, q, hq, line_through (hA L (hGA hL))
      (Finset.mem_filter.mp hpL).2 (Finset.mem_filter.mp hqL).2 hpq⟩
  exact hsmall.not_ge (hGsize.trans (Nat.mul_le_mul_left k (Finset.card_le_card
    (fun L hL => Finset.mem_inter.mpr ⟨hpair hL (by decide), hpair hL (by decide)⟩))))

end OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R1
