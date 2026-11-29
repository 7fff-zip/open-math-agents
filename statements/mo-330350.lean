import Mathlib

/-!
# Colouring k cliques of order k that pairwise share at most one vertex

Source: https://mathoverflow.net/questions/330350
Credit: @jarrettbranch

The question: *Consider a graph formed by k k order cliques sharing at most one point* and asks
whether such a graph is always `k`-colourable (this is the Erdős–Faber–Lovász conjecture).

Conventions:
* The cliques are `k ≥ 1` vertex sets `C_1, …, C_k` of size `k` in a finite type `V`, any two
  sharing at most one vertex. The graph joins two distinct vertices when some `C_i` contains both.
  (Vertices outside all cliques are isolated and do not matter.)
* `main` states that the graph is `k`-colourable.
-/

namespace OMA.S_mo_330350

/-- The union of the cliques `C i`. -/
def unionGraph {V : Type} {k : ℕ} (C : Fin k → Finset V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ i, u ∈ C i ∧ v ∈ C i

/-- The question of mo-330350, in the affirmative. -/
theorem main : ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V] (C : Fin k → Finset V), 1 ≤ k →
    (∀ i, (C i).card = k) → (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) →
    (unionGraph C).Colorable k := by
  sorry

end OMA.S_mo_330350
