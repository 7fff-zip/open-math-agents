import Mathlib

/-!
# A weak form of the 1-2-3 conjecture

Source: https://mathoverflow.net/questions/147407
Credit: @jarrettbranch

The 1-2-3 conjecture: every simple graph other than `K_2` has an edge labelling with labels in
`{1, 2, 3}` whose vertex sums form a proper vertex colouring. The question asks whether the weaker
statement holds: *For any simple graph G there are three natural numbers p_G, q_G, r_G* such that
the edges can be labelled from `{p_G, q_G, r_G}` with the vertex sums forming a proper colouring.

Conventions:
* `G` is a finite simple graph with no isolated edge (a component `K_2`, whose two vertices always
  get equal sums; the original conjecture excludes `K_2` for the same reason).
* A labelling is `w : Sym2 V → ℕ` with `w e ∈ {p, q, r}` on edges; the vertex sum at `v` is
  `Σ_{u ∼ v} w(s(v, u))`.
* `main` states the weak form.
-/

namespace OMA.S_mo_147407

/-- The question of mo-147407, in the affirmative. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ u v, G.Adj u v → ¬ (G.degree u = 1 ∧ G.degree v = 1)) →
    ∃ p q r : ℕ, ∃ w : Sym2 V → ℕ, (∀ e ∈ G.edgeSet, w e = p ∨ w e = q ∨ w e = r) ∧
      ∀ u v, G.Adj u v →
        ∑ x ∈ G.neighborFinset u, w s(u, x) ≠ ∑ x ∈ G.neighborFinset v, w s(v, x) := by
  sorry

end OMA.S_mo_147407
