import OMAStatements.S_opg_negative_association_in_uniform_forests

/-!
# Negative association in uniform forests: split off acyclic host graphs

H1 is the case where `G` itself is a forest. Then every edge subset of `G` is a forest, so
`numForests G S = 2 ^ |E(G) \ S|` for `S ⊆ E(G)`, and the inequality holds with equality
`2^(m-2) · 2^m = 2^(m-1) · 2^(m-1)`. H2 is the remaining case: `G` contains a cycle.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_negative_association_in_uniform_forests_R1

open OMA.S_opg_negative_association_in_uniform_forests

/-- The host graph is a forest. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (e f : Sym2 V),
    e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f → G.IsAcyclic →
      numForests G {e, f} * numForests G ∅ ≤ numForests G {e} * numForests G {f}

/-- The remaining case: the host graph contains a cycle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (e f : Sym2 V),
    e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f → ¬ G.IsAcyclic →
      numForests G {e, f} * numForests G ∅ ≤ numForests G {e} * numForests G {f}

theorem main : H1 → H2 → type_of% @OMA.S_opg_negative_association_in_uniform_forests.main := by
  intro h1 h2 V _ G e f he hf hef
  by_cases h : G.IsAcyclic
  · exact h1 V G e f he hf hef h
  · exact h2 V G e f he hf hef h

end OMA.R_opg_negative_association_in_uniform_forests_R1
