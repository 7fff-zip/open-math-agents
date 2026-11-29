import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1
import Mathlib

/-!
# Horizontal Four-Point Line Elimination for Sixteen-Color Anchor Curve Capture (`R3`)

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1.H2` by eliminating horizontal four-point
lines: distinct horizontal four-point lines are pairwise disjoint on `T`, so at most
`|T| / 4 ≤ n / 4` lines in `G'` are horizontal, leaving `G'' ⊆ G'` satisfying
`n^2 ≤ (2 * s) * G''.card` with all lines strictly oblique (neither vertical nor horizontal).
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Removing horizontal lines from a quadratic family `G` of four-point lines of `T` (`|T| ≤ n`)
preserves quadratic density (`n^2 ≤ (2 * s) * G'.card`) for `n ≥ s`. -/
def H1 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ T : Finset ℝ², T.card ≤ n →
      ∀ G : Finset (AffineSubspace ℝ ℝ²), n ^ 2 ≤ s * G.card →
        (∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
        ∃ G' ⊆ G, n ^ 2 ≤ (2 * s) * G'.card ∧
          ∀ L ∈ G', ∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 1 ≠ q 1

/-- Curve capture for strictly oblique (neither vertical nor horizontal) four-point lines with
separated secants and a common sixteen-color witness system. -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ T V B : Finset ℝ², T.card ≤ n → B ⊆ V → V ⊆ T →
      NonCollinearFor 5 (T : Set ℝ²) → B.card ^ 2 ≤ C * n →
      ∀ (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
        (G' : Finset (AffineSubspace ℝ ℝ²)), n ^ 2 ≤ s * G'.card →
      (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
        ∃ a ∈ W p, ∃ b ∈ W p, ∃ c' ∈ W p, ∃ e ∈ W p,
          a ≠ b ∧ c' ≠ e ∧ line[ℝ, a, b] ≠ line[ℝ, c', e] ∧
          p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c', e]) →
      (∀ L ∈ G', 3 ≤ (V.filter (fun p => p ∈ L)).card) →
      (∀ L ∈ G', L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ p ∈ T, p ∈ L → p ∉ B) ∧
        (∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L → p ≠ q →
          ∀ a ∈ W p, ∀ b ∈ W p, ∀ z ∈ W q, z ∉ line[ℝ, a, b]) ∧
        (∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) ∧
        ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧
          ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i, j)) →
      ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
        c * (n : ℝ) ≤ (V.filter (fun p => eval (fun i => p i) P = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 s C hs
  obtain ⟨N₁, hN₁⟩ := h1 s hs
  obtain ⟨d, c, hc, N₂, hN₂⟩ := h2 (2 * s) C (by omega)
  refine ⟨d, c, hc, max N₁ N₂, ?_⟩
  intro n hn T V B hTn hBV hVT hcap hBC W χ G hGcard hW hV3 hGprop
  obtain ⟨G', hG'sub, hG'card, hnonh⟩ :=
    hN₁ n ((le_max_left N₁ N₂).trans hn) T hTn G hGcard (fun L hL => (hGprop L hL).1)
  refine hN₂ n ((le_max_right N₁ N₂).trans hn) T V B hTn hBV hVT hcap hBC W χ G' hG'card
    hW (fun L hL => hV3 L (hG'sub hL)) ?_
  intro L hL
  obtain ⟨hfour, hnotB, hsep, hnonv, hpts⟩ := hGprop L (hG'sub hL)
  exact ⟨hfour, hnotB, hsep, fun p hp q hq hpL hqL hpq =>
    ⟨hnonv p hp q hq hpL hqL hpq, hnonh L hL p hp q hq hpL hqL hpq⟩, hpts⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R3
