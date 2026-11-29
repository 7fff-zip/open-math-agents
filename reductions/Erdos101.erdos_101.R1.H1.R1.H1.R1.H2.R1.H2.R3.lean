import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Horizontal-Triple Elimination for Three-Partite Collinear-Triple Curve Capture (`R3`)

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1.H2` by discarding horizontal triples:
1. `H1`: in any line-injective family `T` of non-vertical collinear triples across pairwise
   disjoint sets `W1, W2, W3`, distinct horizontal triples lie on distinct horizontal lines
   and therefore have distinct first points in `W1`, so at most `|W1 ∪ W2 ∪ W3|` triples are
   horizontal, leaving at least `(η / 2) |W1 ∪ W2 ∪ W3|^2` triples with pairwise distinct
   second coordinates.
2. `H2`: three-partite curve capture restricted to strictly oblique (neither vertical nor
   horizontal) collinear triples.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Horizontal-triple elimination for line-injective non-vertical three-partite collinear triples. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      N ≤ (W1 ∪ W2 ∪ W3).card →
      ∀ T : Finset (ℝ² × ℝ² × ℝ²),
        η * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ T.card →
        (∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1] ∧
          e.1 0 ≠ e.2.1 0 ∧ e.1 0 ≠ e.2.2 0 ∧ e.2.1 0 ≠ e.2.2 0) →
        (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
        ∃ T' ⊆ T, (η / 2) * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ T'.card ∧
          ∀ e ∈ T', e.1 1 ≠ e.2.1 1 ∧ e.1 1 ≠ e.2.2 1 ∧ e.2.1 1 ≠ e.2.2 1

/-- Curve capture from a quadratic family of strictly oblique (neither vertical nor horizontal)
line-distinct collinear triples across three pairwise disjoint planar point sets. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      N ≤ (W1 ∪ W2 ∪ W3).card →
      NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
      ∀ T' : Finset (ℝ² × ℝ² × ℝ²),
        η * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ T'.card →
        (∀ e ∈ T', e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1] ∧
          e.1 0 ≠ e.2.1 0 ∧ e.1 0 ≠ e.2.2 0 ∧ e.2.1 0 ≠ e.2.2 0 ∧
          e.1 1 ≠ e.2.1 1 ∧ e.1 1 ≠ e.2.2 1 ∧ e.2.1 1 ≠ e.2.2 1) →
        (T' : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
            ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 η hη
  obtain ⟨N₁, hN₁⟩ := h1 η hη
  obtain ⟨d, c, hc, N₂, hN₂⟩ := h2 (η / 2) (by linarith)
  refine ⟨d, c, hc, max N₁ N₂, ?_⟩
  intro W1 W2 W3 hd12 hd13 hd23 hN hcap T hTcard hTmem hTinj
  obtain ⟨T', hT'sub, hT'card, hnonh⟩ :=
    hN₁ W1 W2 W3 hd12 hd13 hd23 ((le_max_left N₁ N₂).trans hN) T hTcard hTmem hTinj
  refine hN₂ W1 W2 W3 hd12 hd13 hd23 ((le_max_right N₁ N₂).trans hN) hcap T' hT'card ?_
    (hTinj.mono (Finset.coe_subset.mpr hT'sub))
  intro e he
  obtain ⟨h1m, h2m, h3m, hcol, hx1, hx2, hx3⟩ := hTmem e (hT'sub he)
  obtain ⟨hy1, hy2, hy3⟩ := hnonh e he
  exact ⟨h1m, h2m, h3m, hcol, hx1, hx2, hx3, hy1, hy2, hy3⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R3
