import OMAStatements.S_opg_jones_conjecture

-- Reduction opg-jones-conjecture.R1 of Jones' conjecture
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_jones_conjecture_R1

open SimpleGraph OMA.S_opg_jones_conjecture

-- The hard core: Jones for planar graphs with at most one component and no bridges.
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → G.Preconnected →
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    feedbackVertexNumber G ≤ 2 * cyclePackingNumber G

-- Bridges occur in no cycle: Mathlib SimpleGraph.IsBridge.notMem_edges_of_isCycle.
-- Removing one therefore preserves both cycle-based optimization parameters.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (e : Sym2 V),
    e ∈ G.edgeSet → G.IsBridge e →
    feedbackVertexNumber G = feedbackVertexNumber (G.deleteEdges {e}) ∧
    cyclePackingNumber (G.deleteEdges {e}) = cyclePackingNumber G

-- Restrict a plane drawing to a spanning subgraph or an induced subgraph.
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), IsPlanar G →
    (∀ (H : SimpleGraph V), H ≤ G → IsPlanar H) ∧
    (∀ S : Set V, IsPlanar (G.induce S))

-- Elementary disjoint-union rules: feedback sets unite and cycle packings concatenate.
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S : Set V),
    (∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v) →
    feedbackVertexNumber G ≤
      feedbackVertexNumber (G.induce S) + feedbackVertexNumber (G.induce Sᶜ) ∧
    cyclePackingNumber (G.induce S) + cyclePackingNumber (G.induce Sᶜ) ≤
      cyclePackingNumber G

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_opg_jones_conjecture.main := by
  classical
  intro h1 h2 h3 h4
  suffices all : ∀ n (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → IsPlanar G →
      feedbackVertexNumber G ≤ 2 * cyclePackingNumber G by
    intro V inst G hp
    exact all (Fintype.card V) V G rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V inst G hn hp
    have on_edges : ∀ m (K : SimpleGraph V), K.edgeFinset.card = m → IsPlanar K →
        feedbackVertexNumber K ≤ 2 * cyclePackingNumber K := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m je =>
        intro K hm hK
        by_cases hc : K.Preconnected
        · by_cases hb : ∀ e ∈ K.edgeSet, ¬ K.IsBridge e
          · exact h1 V K hK hc hb
          · push Not at hb
            obtain ⟨e, he, hb⟩ := hb
            have hlt : (K.deleteEdges {e}).edgeFinset.card < m := by
              rw [← hm]
              apply Finset.card_lt_card
              apply Finset.ssubset_iff_subset_ne.mpr
              refine ⟨edgeFinset_mono (K.deleteEdges_le _), ?_⟩
              intro heq
              have he' : e ∈ (K.deleteEdges {e}).edgeFinset :=
                heq.symm ▸ (show e ∈ K.edgeFinset by simpa using he)
              simpa only [mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff,
                Set.mem_singleton_iff, not_true_eq_false, and_false] using he'
            have bound := je _ hlt (K.deleteEdges {e}) (by congr 1; ext a; simp)
              ((h3 V K hK).1 _ (K.deleteEdges_le _))
            obtain ⟨hf, hcp⟩ := h2 V K e he hb
            simpa [← hf, hcp] using bound
        · change ¬ ∀ u v, K.Reachable u v at hc
          push Not at hc
          obtain ⟨x, y, hxy⟩ := hc
          let S : Set V := {v | K.Reachable x v}
          have hx : x ∈ S := Reachable.refl _
          have hy : y ∈ Sᶜ := hxy
          have hsep : ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ K.Adj u v := by
            intro u hu v hv huv
            exact hv (hu.trans huv.reachable)
          obtain ⟨hf, hcp⟩ := h4 V K S hsep
          have hsmall : Fintype.card S < n := by
            rw [← hn]
            exact Fintype.card_subtype_lt hy
          have hsmallc : Fintype.card ↥(Sᶜ) < n := by
            rw [← hn]
            exact Fintype.card_subtype_lt (show x ∉ Sᶜ by simpa using hx)
          have bS := ih _ hsmall S (K.induce S) rfl ((h3 V K hK).2 S)
          have bSc := ih _ hsmallc ↥(Sᶜ) (K.induce Sᶜ) rfl ((h3 V K hK).2 Sᶜ)
          omega
    exact on_edges G.edgeFinset.card G rfl hp

end OMA.R_opg_jones_conjecture_R1
