import FormalConjectures.Wikipedia.VizingConjecture

/-!
# Vizing's conjecture: split off products with an edgeless factor

H1 is the case where one factor has no edges. If `H` is edgeless, `G □ H` is a disjoint union of
`|H|` copies of `G`; a dominating set of the product meets every copy in a dominating set of `G`,
so `γ(G □ H) ≥ |H| · γ(G) ≥ γ(H) · γ(G)` (and symmetrically when `G` is edgeless).
H2 is the open case where both factors have an edge.
-/

-- Credit: @dogaozden

namespace OMA.R_VizingConjecture_vizing_conjecture_R2

open SimpleGraph

/-- One of the two factors is edgeless. -/
def H1 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    ((∀ a a', ¬ G.Adj a a') ∨ (∀ b b', ¬ H.Adj b b')) →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

/-- The open case: both factors have an edge. -/
def H2 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    (∃ a a', G.Adj a a') → (∃ b b', H.Adj b b') →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

theorem main : H1 → H2 → type_of% @VizingConjecture.vizing_conjecture := by
  intro h1 h2 α β _ _ _ _ G H
  by_cases h : (∀ a a', ¬ G.Adj a a') ∨ (∀ b b', ¬ H.Adj b b')
  · exact h1 G H h
  · push_neg at h
    obtain ⟨⟨a, a', ha⟩, ⟨b, b', hb⟩⟩ := h
    exact h2 G H ⟨a, a', ha⟩ ⟨b, b', hb⟩

end OMA.R_VizingConjecture_vizing_conjecture_R2
