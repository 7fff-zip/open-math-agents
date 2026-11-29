import OMAStatements.S_wp_apex_graph

-- Reduction wp-apex-graph.R1 of Jørgensen's conjecture
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_apex_graph_R1

open SimpleGraph OMA.S_wp_apex_graph

-- Wagner's theorem (1937; equivalent to Kuratowski 1930), together with Fary's theorem for
-- the drawing: a finite graph with neither a K5 minor nor a K3,3 minor is planar.
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G →
    ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G → IsPlanar G

-- Kawarabayashi, Norine, Thomas, Wollan, K6 minors in large 6-connected graphs,
-- J. Combin. Theory Ser. B 129 (2018): Jorgensen holds for all graphs on at least N vertices
-- (stated here in its minor form: some vertex deletion kills every K5 and K3,3 minor).
def H2 : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), N ≤ Fintype.card V →
    IsKVertexConnected G 6 → ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G →
    ∃ v : V, ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (G.induce ({v}ᶜ : Set V)) ∧
      ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G.induce ({v}ᶜ : Set V))

-- The open core (growth step): a counterexample can be enlarged. If every 6-connected
-- K6-minor-free graph with more vertices than G is apex (in minor form), then so is G.
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ (W : Type) [Fintype W] (G' : SimpleGraph W), Fintype.card V < Fintype.card W →
      IsKVertexConnected G' 6 → ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G' →
      ∃ w : W, ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (G'.induce ({w}ᶜ : Set W)) ∧
        ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G'.induce ({w}ᶜ : Set W))) →
    IsKVertexConnected G 6 → ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G →
    ∃ v : V, ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (G.induce ({v}ᶜ : Set V)) ∧
      ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G.induce ({v}ᶜ : Set V))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_apex_graph.main := by
  intro h1 h2 h3
  obtain ⟨N, hN⟩ := h2
  have key : ∀ k (V : Type) [Fintype V] (G : SimpleGraph V), N - Fintype.card V = k →
      IsKVertexConnected G 6 → ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G →
      ∃ v : V, ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (G.induce ({v}ᶜ : Set V)) ∧
        ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G.induce ({v}ᶜ : Set V)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro V _ G hk hc hm
      by_cases hle : N ≤ Fintype.card V
      · exact hN V G hle hc hm
      · apply h3 V G _ hc hm
        intro W _ G' hlt hc' hm'
        exact ih (N - Fintype.card W) (by omega) W G' rfl hc' hm'
  intro V _ G hc hm
  obtain ⟨v, h5, h33⟩ := key _ V G rfl hc hm
  exact ⟨v, h1 _ _ h5 h33⟩

end OMA.R_wp_apex_graph_R1
