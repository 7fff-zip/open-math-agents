import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1
import Mathlib

/-!
# Horizontal Three-Point Line Elimination for Twelve-Anchor-Disjoint Capture (`R3`)

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1.H2` by eliminating horizontal three-point
lines: distinct horizontal lines are pairwise disjoint on `W` and each line in `A'` carries three
distinct points of `W`, so at most `|W| / 3` lines in `A'` are horizontal, leaving a dense
subfamily `A'' ⊆ A'` (`|A''| ≥ (η / 2) |W|^2`) of strictly oblique lines.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Horizontal-line elimination for a dense family of three-point lines of `W`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ W : Finset ℝ², N ≤ W.card →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ) ^ 2 ≤ A.card →
        (∀ L ∈ A, ∃ p₁ ∈ W, ∃ p₂ ∈ W, ∃ p₃ ∈ W,
          p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L) →
        ∃ A' ⊆ A, (η / 2) * (W.card : ℝ) ^ 2 ≤ A'.card ∧
          ∀ L ∈ A', ∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q → p 1 ≠ q 1

/-- Bounded-degree curve capture for a dense family of strictly oblique twelve-anchor-disjoint
three-point lines. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    B ⊆ W → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card →
    ∀ A' : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ) ^ 2 ≤ A'.card →
      (∀ L ∈ A', (∀ q ∈ B, q ∉ L) ∧
        (∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) ∧
        ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
          p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
          L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
          ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
            ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
            ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
            line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
            line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
            line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃]) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1.H2 := by
  intro h1 h2 C η hη
  obtain ⟨N₁, hN₁⟩ := h1 η hη
  obtain ⟨d, c, hc, N₂, hN₂⟩ := h2 C (η / 2) (by linarith)
  refine ⟨d, c, hc, max N₁ N₂, ?_⟩
  intro W B hN hcap hBW hBC A hAcard hAprop
  have hA3 : ∀ L ∈ A, ∃ p₁ ∈ W, ∃ p₂ ∈ W, ∃ p₃ ∈ W,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L := by
    intro L hL
    obtain ⟨_, _, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L, _⟩ := hAprop L hL
    exact ⟨p₁, (Finset.mem_sdiff.mp hp₁).1, p₂, (Finset.mem_sdiff.mp hp₂).1,
      p₃, (Finset.mem_sdiff.mp hp₃).1, h12, h13, h23, hLeq, hp₃L⟩
  obtain ⟨A', hA'sub, hA'card, hnonh⟩ := hN₁ W ((le_max_left N₁ N₂).trans hN) A hAcard hA3
  refine hN₂ W B ((le_max_right N₁ N₂).trans hN) hcap hBW hBC A' hA'card ?_
  intro L hL
  obtain ⟨hnotB, hnonv, hrest⟩ := hAprop L (hA'sub hL)
  exact ⟨hnotB, fun p hp q hq hpL hqL hpq =>
    ⟨hnonv p hp q hq hpL hqL hpq, hnonh L hL p hp q hq hpL hqL hpq⟩, hrest⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R3
