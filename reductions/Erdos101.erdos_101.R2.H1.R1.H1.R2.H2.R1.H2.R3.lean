import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1
import Mathlib

/-!
# Horizontal-Triple Elimination for Scalar Homogeneous Weighting (`R3`)

We reduce `OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1.H2` by discarding horizontal triples:
since `T'` is line-injective and non-vertical, distinct horizontal triples lie on distinct
horizontal lines and hence have distinct first points in `S`, so at most `|S|` triples are
horizontal, leaving at least `(ρ / 2) |S|^2` strictly oblique triples.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Horizontal-triple elimination for a non-vertical line-injective tripartite triple family. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    ∀ T : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T.card →
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T, (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
      ∃ T' ⊆ T, (ρ / 2) * (S.card : ℝ) ^ 2 ≤ T'.card ∧
        ∀ e ∈ T', (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1

/-- Scalar homogeneous weighting on a dense strictly oblique tripartite collinear-triple family. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ S1 S2 S3 : Finset ℝ²,
      S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
    ∀ T' : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T'.card →
      (T' : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T', (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1) →
    ∃ U ⊆ T', η * (S.card : ℝ) ^ 2 ≤ U.card ∧
      ∃ h s : ℝ² → ℝˣ, (∀ x ∈ S, s x ≠ 1) ∧
        ∀ e ∈ U, ∀ t : ℝ,
          (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
          (h e.2.2 : ℝ) = (1 - (s e.1 : ℝ)) * (h e.1 : ℝ) + (s e.1 : ℝ) * (h e.2.1 : ℝ) ∧
          t * (h e.2.2 : ℝ) = (s e.1 : ℝ) * (h e.2.1 : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 ρ hρ
  obtain ⟨N₁, hN₁⟩ := h1 ρ hρ
  obtain ⟨η, hη, N₂, hN₂⟩ := h2 (ρ / 2) (by linarith)
  refine ⟨η, hη, max N₁ N₂, ?_⟩
  intro S hN hcap S1 S2 S3 hS T hTcard hTinj hTmem
  obtain ⟨T', hT'sub, hT'card, hnonh⟩ :=
    hN₁ S ((le_max_left N₁ N₂).trans hN) T hTcard hTinj (fun e he => (hTmem e he).2.2.2.2.2)
  obtain ⟨U, hUsub, hUcard, h, s, hs1, hUeq⟩ :=
    hN₂ S ((le_max_right N₁ N₂).trans hN) hcap S1 S2 S3 hS T' hT'card
      (hTinj.mono (Finset.coe_subset.mpr hT'sub))
      (fun e he => let ⟨a1, a2, a3, a4, a5, a6⟩ := hTmem e (hT'sub he)
        ⟨a1, a2, a3, a4, a5, a6, hnonh e he⟩)
  exact ⟨U, hUsub.trans hT'sub, hUcard, h, s, hs1, hUeq⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R3
