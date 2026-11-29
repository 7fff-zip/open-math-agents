import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1

-- Reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5 of step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2
-- Credit: @Dolcruz

/-!
# Three-Coordinate Minimum-Degree Core Extraction for Non-Vertical Barycentric Triples (`R2.H1.R3.H2.R1.H2.R5`)

We reduce `OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1.H2` by isolating a three-coordinate
minimum-degree peeling step on finite triple families `T₁ ⊆ S × S × S`:

1. `H1` (Three-coordinate minimum-degree core extraction): maximizing the linear potential
   `Φ(T) = |T| - (η₀ / 6) * |S| * (|π₁(T)| + |π₂(T)| + |π₃(T)|)` over subsets `T ⊆ T₁` yields a
   subfamily `T₂ ⊆ T₁` retaining at least `(η₀ / 2) * |S|²` triples in which every active element
   in each of the three coordinates appears in at least `(η₀ / 6) * |S|` triples of `T₂`.
2. `H2` (Bounded triangle-ratio subsystem extraction from a minimum-degree non-vertical core):
   the parent problem equipped with the uniform three-coordinate minimum-degree lower bound
   `(η₀ / 3) * |S|` on every triple in `T₂`.

Because `T₂ ⊆ T₁` preserves `ExplicitDisjoint`, line injectivity, non-verticality, and the
barycentric relations `a, b, d` (and any `T ⊆ T₂` satisfies `T ⊆ T₁`), `H2` is no stronger than
the parent step while giving linear degree in every coordinate at every active vertex.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Every dense triple family `T₁ ⊆ S × S × S` contains a subfamily `T₂ ⊆ T₁` of density `η₀ / 2`
whose active vertices have degree at least `(η₀ / 6) * |S|` in every coordinate. -/
def H1 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∀ S : Finset ℝ², ∀ T₁ : Finset (S × S × S),
    η₀ * (S.card : ℝ) ^ 2 ≤ T₁.card →
    ∃ T₂ ⊆ T₁, (η₀ / 2) * (S.card : ℝ) ^ 2 ≤ T₂.card ∧
      ∀ e ∈ T₂,
        (η₀ / 6) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.1 = e.1)).card ∧
        (η₀ / 6) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.2.1 = e.2.1)).card ∧
        (η₀ / 6) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.2.2 = e.2.2)).card

/-- Bounded triangle-ratio subsystem extraction from a non-vertical barycentric triple system
with uniform linear minimum degree in all three coordinates. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T₂ : Finset (S × S × S), ExplicitDisjoint T₂ → η₀ * (S.card : ℝ) ^ 2 ≤ T₂.card →
      (T₂ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₂, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
      (∀ e ∈ T₂,
        (η₀ / 3) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.1 = e.1)).card ∧
        (η₀ / 3) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.2.1 = e.2.1)).card ∧
        (η₀ / 3) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.2.2 = e.2.2)).card) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₂, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T₂ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
        (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1.H2 := by
  intro hpeel hcore η₀ hη₀
  obtain ⟨k, η, hη, N, hN⟩ := hcore (η₀ / 2) (by linarith)
  refine ⟨k, η, hη, N, ?_⟩
  intro S hSN hcap T₁ hED hT₁card hT₁inj hT₁el a b d habd
  obtain ⟨T₂, hT₂sub, hT₂card, hT₂deg⟩ := hpeel η₀ hη₀ S T₁ hT₁card
  have hED₂ : ExplicitDisjoint T₂ :=
    ⟨fun _ _ _ _ ha hb => hED.inj₀ (hT₂sub ha) (hT₂sub hb),
     fun _ _ _ _ ha hb => hED.inj₁ (hT₂sub ha) (hT₂sub hb),
     fun _ _ _ _ ha hb => hED.inj₂ (hT₂sub ha) (hT₂sub hb)⟩
  have hdeg' : ∀ e ∈ T₂,
      ((η₀ / 2) / 3) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.1 = e.1)).card ∧
      ((η₀ / 2) / 3) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.2.1 = e.2.1)).card ∧
      ((η₀ / 2) / 3) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.2.2 = e.2.2)).card := by
    intro e he
    have h := hT₂deg e he
    have hdiv : (η₀ / 2) / 3 = η₀ / 6 := by ring
    rw [hdiv]
    exact h
  obtain ⟨T, hTsub, hTcard, K, hKcard, hK⟩ :=
    hN S hSN hcap T₂ hED₂ hT₂card (hT₁inj.mono (Finset.coe_subset.mpr hT₂sub))
      (fun e he => hT₁el e (hT₂sub he)) hdeg' a b d (fun e he => habd e (hT₂sub he))
  exact ⟨T, hTsub.trans hT₂sub, hTcard, K, hKcard, hK⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5
