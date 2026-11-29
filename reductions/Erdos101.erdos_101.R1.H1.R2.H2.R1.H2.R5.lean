import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1

-- Reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5 of step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2
-- Credit: @Dolcruz

/-!
# High-Degree Core Extraction for Non-Vertical Rainbow Curve Capture (`R1.H1.R2.H2.R1.H2.R5`)

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1.H2` by isolating a linear-degree core inside
the color class `W0`:

1. `H1` (High-degree rainbow core extraction): since every line `L ∈ B'` meets `W0` in a unique
   point, averaging over `W0` discards all points of `W0` incident to fewer than `(η / 2) |S|`
   lines of `B'`, leaving a subset `W0' ⊆ W0` and subfamily `B'' ⊆ B'` with:
   - `(η / 2) |S|² ≤ |B''|`,
   - `(η / 2) |S| ≤ |W0'|` (via the pencil bound `3 * deg(p) ≤ |S|`),
   - every line `L ∈ B''` meets `W0'` in a unique point, and
   - every point `p ∈ W0'` lies on at least `(η / 2) |S|` lines of `B''`.
2. `H2` (Linear-degree rainbow curve capture): the same non-vertical four-partite rainbow curve
   capture problem under the additional uniform minimum-degree guarantee
   `∀ p ∈ W0, η * |S| ≤ (B'.filter (fun L => p ∈ L)).card`.

Because `H2` strictly adds a uniform minimum-degree hypothesis on `W0` (and `W0' ⊆ W0`), it is
no stronger than the parent step while making every point of the target color class `W0` carry
a dense pencil of rainbow four-point lines.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- High-degree core extraction on `W0`: passing to points of `W0` with pencil degree at least
`(η / 2) |S|` retains at least `(η / 2) |S|²` rainbow lines and at least `(η / 2) |S|` points of `W0`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η →
    ∀ S W0 W1 W2 W3 : Finset ℝ²,
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      ∀ B' : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B'.card →
        (∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        ∃ W0' ⊆ W0, ∃ B'' ⊆ B',
          (η / 2) * (S.card : ℝ) ≤ W0'.card ∧
          (η / 2) * (S.card : ℝ) ^ 2 ≤ B''.card ∧
          (∀ L ∈ B'', (W0'.filter (fun p => p ∈ L)).card = 1) ∧
          (∀ p ∈ W0', (η / 2) * (S.card : ℝ) ≤ (B''.filter (fun L => p ∈ L)).card)

/-- Non-vertical four-partite rainbow curve capture under a uniform linear pencil-degree lower
bound on every point of `W0`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      ∀ B' : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B'.card →
        (∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ B', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
        (∀ p ∈ W0, η * (S.card : ℝ) ≤ (B'.filter (fun L => p ∈ L)).card) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1.H2 := by
  intro hcore hcap η hη
  obtain ⟨d, c, hc, N, hN⟩ := hcap (η / 2) (by linarith)
  refine ⟨d, c, hc, N, ?_⟩
  intro S W0 W1 W2 W3 hSN h0 h1 h2 h3 hd01 hd02 hd03 hd12 hd13 hd23 hnc
    _hW0 hW1 hW2 hW3 B' hB' hBr hnonv
  obtain ⟨W0', hW0'sub, B'', hB''sub, hW0'card, hB''card, hW0'uniq, hdeg⟩ :=
    hcore η hη S W0 W1 W2 W3 h0 h1 h2 h3 hd01 hd02 hd03 hd12 hd13 hd23 B' hB' hBr
  have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  obtain ⟨F, hFne, hFdeg, hFcnt⟩ :=
    hN S W0' W1 W2 W3 hSN (hW0'sub.trans h0) h1 h2 h3
      (hd01.mono_left hW0'sub) (hd02.mono_left hW0'sub) (hd03.mono_left hW0'sub)
      hd12 hd13 hd23 hnc
      hW0'card (by nlinarith) (by nlinarith) (by nlinarith)
      B'' hB''card
      (fun L hL =>
        let h := hBr L (hB''sub hL)
        ⟨h.1, hW0'uniq L hL, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      (fun L hL => hnonv L (hB''sub hL))
      hdeg
  refine ⟨F, hFne, hFdeg, hFcnt.trans ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hW0'sub)

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5
