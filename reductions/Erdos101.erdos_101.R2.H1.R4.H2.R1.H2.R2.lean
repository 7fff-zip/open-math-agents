import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R1

/-! Reduce barycentric potential quantization to consistency on five triples and short-path gluing. -/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R2

open EuclideanGeometry
open scoped Classical

/- Extract a dense family free of inconsistent systems on at most five triples.
The potentials in this test can be chosen afresh for each small system. -/
def H1 : Prop :=
  ∀ ρ' δ : ℝ, 0 < ρ' → 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ V0 V1 V2 : Finset ℝ²,
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V1 V2 →
      ∀ T' : Finset (V × V × V), ρ' * (V.card : ℝ) ^ 2 ≤ (T'.card : ℝ) →
        (T' : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T', (e.1 : ℝ²) ∈ V0 ∧ (e.2.1 : ℝ²) ∈ V1 ∧ (e.2.2 : ℝ²) ∈ V2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T',
          δ * (V.card : ℝ) ≤ ((T'.filter (fun f => f.1 = e.1)).card : ℝ) ∧
          δ * (V.card : ℝ) ≤ ((T'.filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
          δ * (V.card : ℝ) ≤ ((T'.filter (fun f => f.2.2 = e.2.2)).card : ℝ)) →
        ∃ W ⊆ T', η * (V.card : ℝ) ^ 2 ≤ (W.card : ℝ) ∧
          ∀ S ⊆ W, S.card ≤ 5 → ∃ α β γ : V → ℝ,
            ∀ e ∈ S, ∀ t : ℝ, (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
              Real.log |1 - t| + α e.1 = γ e.2.2 ∧ Real.log |t| + β e.2.1 = γ e.2.2

/- Short-path gluing. Choose a root in the second part, and retain triples
whose first vertex is adjacent to the root. Averaging the number retained
counts length-two walks in the first/second incidence graph. Every retained
vertex has a path of at most two triples to the root. Two such paths and a
test triple use at most five triples, so the local equations certify that
the potentials transported along the chosen paths agree on each test edge. -/
def H2 : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ η : ℝ, 0 < η ∧ ∀ V : Finset ℝ²,
    ∀ W : Finset (V × V × V), θ * (V.card : ℝ) ^ 2 ≤ (W.card : ℝ) →
      (W : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ W, (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ S ⊆ W, S.card ≤ 5 → ∃ α β γ : V → ℝ,
            ∀ e ∈ S, ∀ t : ℝ, (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
              Real.log |1 - t| + α e.1 = γ e.2.2 ∧ Real.log |t| + β e.2.1 = γ e.2.2) →
      ∃ U ⊆ W, η * (V.card : ℝ) ^ 2 ≤ (U.card : ℝ) ∧ ∃ α β γ : V → ℝ,
        ∀ e ∈ U, ∀ t : ℝ, (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
          Real.log |1 - t| + α e.1 = γ e.2.2 ∧ Real.log |t| + β e.2.1 = γ e.2.2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1.H2 := by
  intro extract glue ρ δ hρ hδ
  obtain ⟨θ, hθ, N, hN⟩ := extract ρ δ hρ hδ
  obtain ⟨η, hη, hglue⟩ := glue θ hθ
  refine ⟨1, η, hη, N, ?_⟩
  intro V hsize hnc V0 V1 V2 h0 h1 h2 d01 d02 d12 T hcard hinj hmem hdeg
  obtain ⟨W, hWT, hW, hlocal⟩ :=
    hN V hsize hnc V0 V1 V2 h0 h1 h2 d01 d02 d12 T hcard hinj hmem hdeg
  have hgeom : ∀ e ∈ W, (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
    intro e he
    obtain ⟨ha, hb, _, _, hc⟩ := hmem e (hWT he)
    exact ⟨fun hab => Finset.disjoint_left.mp d01 (hab ▸ ha) hb, hc⟩
  obtain ⟨U, hUW, hU, α, β, γ, hfit⟩ :=
    hglue V W hW (hinj.mono (Finset.coe_subset.mpr hWT)) hgeom hlocal
  refine ⟨U, hUW.trans hWT, hU, α, β, γ, {0}, by simp, ?_⟩
  intro e he t ht
  obtain ⟨hleft, hright⟩ := hfit e he t ht
  exact ⟨Finset.mem_singleton.mpr (sub_eq_zero.mpr hleft),
    Finset.mem_singleton.mpr (sub_eq_zero.mpr hright)⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R2
