import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Horizontal Four-Point Line Elimination for First-Balanced Marked Triple Lifting (`R3`)

We reduce `OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1.H2` by eliminating horizontal four-point
lines: distinct horizontal four-point lines are pairwise disjoint on `S`, so at most `|S| / 4`
lines in `A` are horizontal, leaving a quadratic family `A' ⊆ A` of strictly oblique (neither
vertical nor horizontal) four-point lines.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Removing horizontal lines from a quadratic family `A` of four-point lines of `S` preserves
at least half of the lines for sufficiently large `|S|`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ) ^ 2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ A' ⊆ A, (δ / 2) * (S.card : ℝ) ^ 2 ≤ A'.card ∧
        ∀ L ∈ A', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 1 ≠ q 1

/-- First-balanced marked triple extraction from a quadratic family of strictly oblique four-point
lines. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ) ^ 2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      ∃ T : Finset (S × S × S), ∃ a b : (S × S × S) → ℝˣ, (ExplicitDisjoint T ∧
        (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T, (a e : ℝ) + (b e : ℝ) = 1 ∧
          (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) ∧
        ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧ (∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
          ∃ e ∈ T, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2)
          (x, i) (x, j) → i = j)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 δ hδ
  obtain ⟨N₁, hN₁⟩ := h1 δ hδ
  obtain ⟨ρ, hρ, N₂, hN₂⟩ := h2 (δ / 2) (by linarith)
  refine ⟨ρ, hρ, max N₁ N₂, ?_⟩
  intro S hN hcap A hAcard hAprop
  obtain ⟨A', hA'sub, hA'card, hnonh⟩ :=
    hN₁ S ((le_max_left N₁ N₂).trans hN) A hAcard (fun L hL => (hAprop L hL).1)
  refine hN₂ S ((le_max_right N₁ N₂).trans hN) hcap A' hA'card ?_
  intro L hL
  obtain ⟨hfour, hnonv⟩ := hAprop L (hA'sub hL)
  exact ⟨hfour, fun p hp q hq hpL hqL hpq =>
    ⟨hnonv p hp q hq hpL hqL hpq, hnonh L hL p hp q hq hpL hqL hpq⟩⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3
