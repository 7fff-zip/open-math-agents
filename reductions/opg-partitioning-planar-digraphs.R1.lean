import OMAStatements.S_opg_partitioning_planar_digraphs

-- Reduction opg-partitioning-planar-digraphs.R1 of The Two Color Conjecture
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_partitioning_planar_digraphs_R1

open OMA.S_opg_partitioning_planar_digraphs

-- Elementary restriction of a plane drawing to an induced subgraph.
def H1 : Prop :=
  ∀ (V : Type) (G : Digraph V) (S : Set V),
    IsPlanar (SimpleGraph.fromRel G.Adj) →
      IsPlanar (SimpleGraph.fromRel (fun a b : S => G.Adj a.1 b.1))

-- Elementary dichromatic criticality lemma: a vertex with at most one
-- outneighbor or at most one inneighbor can always be colored last.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V) (v : V), IsOriented G →
    ((∀ a b, G.Adj v a → G.Adj v b → a = b) ∨
     (∀ a b, G.Adj a v → G.Adj b v → a = b)) →
    (∃ c : {x : V // x ≠ v} → Fin 2,
      ∀ i, IsAcyclicOn
        ({ Adj := fun a b : {x : V // x ≠ v} => G.Adj a.1 b.1 } : Digraph _)
        {x | c x = i}) →
    ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {x | c x = i}

-- Elementary strongly connected component gluing: a non-strongly-connected
-- graph is colorable whenever all its proper induced subgraphs are colorable.
-- Every directed cycle lies in one strongly connected component.
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V),
    (¬ ∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∀ (S : Set V) [Fintype S], S ≠ Set.univ →
      ∃ c : S → Fin 2, ∀ i,
        IsAcyclicOn ({ Adj := fun a b : S => G.Adj a.1 b.1 } : Digraph S)
          {x | c x = i}) →
    ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {x | c x = i}

-- Remaining open core: strongly connected planar orientations of minimum
-- indegree and minimum outdegree at least two. Distinct neighbors express
-- the degree conditions without requiring a decidable adjacency relation.
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V),
    IsOriented G → IsPlanar (SimpleGraph.fromRel G.Adj) →
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∀ v, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ v, ∃ a b, a ≠ b ∧ G.Adj a v ∧ G.Adj b v) →
    ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {x | c x = i}

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_opg_partitioning_planar_digraphs.main := by
  intro h1 h2 h3 h4
  classical
  have aux : ∀ n, ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ (G : Digraph V), IsOriented G → IsPlanar (SimpleGraph.fromRel G.Adj) →
        ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {x | c x = i} := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V instV hn G ho hp
      have proper : ∀ (S : Set V) [Fintype S], S ≠ Set.univ →
          ∃ c : S → Fin 2, ∀ i,
            IsAcyclicOn ({ Adj := fun a b : S => G.Adj a.1 b.1 } : Digraph S)
              {x | c x = i} := by
        intro S instS hS
        have hex : ∃ v, v ∉ S := by
          by_contra hc
          apply hS
          ext v
          simp only [Set.mem_univ, iff_true]
          by_contra hv
          exact hc ⟨v, hv⟩
        obtain ⟨v, hv⟩ := hex
        have hcard : Fintype.card S < n := by
          rw [← hn]
          exact Fintype.card_subtype_lt hv
        apply ih (Fintype.card S) hcard S rfl
          ({ Adj := fun a b : S => G.Adj a.1 b.1 } : Digraph S)
        · exact fun a b hab => ho a.1 b.1 hab
        · exact h1 V G S hp
      by_cases hs : ∀ u v, Relation.ReflTransGen G.Adj u v
      · by_cases hl : ∃ v,
          (∀ a b, G.Adj v a → G.Adj v b → a = b) ∨
          (∀ a b, G.Adj a v → G.Adj b v → a = b)
        · obtain ⟨v, hv⟩ := hl
          apply h2 V G v ho hv
          apply proper {x | x ≠ v}
          intro heq
          have : v ∈ ({x : V | x ≠ v} : Set V) := by rw [heq]; trivial
          exact this rfl
        · apply h4 V G ho hp hs
          · intro v
            by_contra hv
            apply hl
            refine ⟨v, Or.inl ?_⟩
            intro a b ha hb
            by_contra hab
            exact hv ⟨a, b, hab, ha, hb⟩
          · intro v
            by_contra hv
            apply hl
            refine ⟨v, Or.inr ?_⟩
            intro a b ha hb
            by_contra hab
            exact hv ⟨a, b, hab, ha, hb⟩
      · exact h3 V G hs proper
  intro V instV G ho hp
  exact aux (Fintype.card V) V rfl G ho hp

end OMA.R_opg_partitioning_planar_digraphs_R1
