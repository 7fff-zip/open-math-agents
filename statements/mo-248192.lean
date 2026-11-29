import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Data.Real.Basic

/-!
# Maximum density of a double-node-colored graph

Source: https://mathoverflow.net/questions/248192

Let `C` be a set of `c` colors. A graph `G` has as nodes the 2-element subsets of `C`, and the
neighborhood of every node is rainbow: any two different neighbors `x, y` of a node have
disjoint pairs of colors. What is the maximum number of edges of `G`, up to constant factors?

The answer (given on the source page) is `Θ(c^3)`. The statement says that there are positive
constants `C₁, C₂` such that, for all large `c`, every such graph has at most `C₂ c^3` edges and
some such graph has at least `C₁ c^3` edges.
-/

namespace OMA.S_mo_248192

/-- The nodes: the 2-element sets of colors, the colors being `Fin c`. -/
abbrev Node (c : ℕ) : Type := {s : Finset (Fin c) // s.card = 2}

/-- Every neighborhood is rainbow: two different neighbors of a node share no color. -/
def Rainbow {c : ℕ} (G : SimpleGraph (Node c)) : Prop :=
  ∀ v x y : Node c, G.Adj v x → G.Adj v y → x ≠ y → Disjoint x.1 y.1

theorem main :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
      (∀ G : SimpleGraph (Node c), Rainbow G → (G.edgeSet.ncard : ℝ) ≤ C₂ * (c : ℝ) ^ 3) ∧
      ∃ G : SimpleGraph (Node c), Rainbow G ∧ C₁ * (c : ℝ) ^ 3 ≤ G.edgeSet.ncard := by
  sorry

end OMA.S_mo_248192
