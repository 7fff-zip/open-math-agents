import Mathlib

namespace OMA.S_arxiv_2402_01006

/-- A copy of a matching has two distinct endpoints for each edge and no shared endpoints. -/
def matchingEdge (t n : ℕ) (v : Fin t × Bool ↪ Fin n) (i : Fin t) : Sym2 (Fin n) :=
  s(v (i, false), v (i, true))

/-- Every matching of the specified size has an edge mapped back to an edge of the copy. -/
def BadEdgeMap (t n : ℕ) (G : SimpleGraph (Fin n)) (f : G.edgeSet → G.edgeSet) : Prop :=
  (∀ e, f e ≠ e) ∧
    ∀ v : Fin t × Bool ↪ Fin n,
      (∀ i, matchingEdge t n v i ∈ G.edgeSet) →
      ∃ (e : G.edgeSet) (i j : Fin t),
        e.val = matchingEdge t n v i ∧ (f e).val = matchingEdge t n v j

/-- The edge counts attainable without a free copy of the given matching. -/
def attainable (t n : ℕ) : Set ℕ :=
  {m | ∃ (G : SimpleGraph (Fin n)) (f : G.edgeSet → G.edgeSet),
    G.edgeSet.ncard = m ∧ BadEdgeMap t n G f}

/-- Theorem 15 (also Theorem 1, part 2) of https://arxiv.org/abs/2402.01006. -/
theorem main :
    ∀ t : ℕ, 3 ≤ t → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      IsGreatest (attainable t n) ((t - 1) * (n - t + 1) + (t - 1).choose 2 + (t - 1)) := by
  sorry

end OMA.S_arxiv_2402_01006
