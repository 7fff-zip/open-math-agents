import Mathlib

/-!
# Perfect matchings of matchable bipartite multigraphs with large minimum degree

Source: https://mathoverflow.net/questions/401842

Question (MathOverflow 401842). Lemma 8.6.5 of Lovász–Plummer gives: a matchable simple bipartite
graph with all degrees at least `d` has at least `d!` perfect matchings. The asker notes that this
fails for non-simple bipartite graphs (multigraphs), exhibits one infinite family `𝒞_k` of
exceptions, and conjectures: *except for a finite number of special infinite families of graphs, if
`G` is a matchable non-simple bipartite graph with `deg v ≥ d` for all vertices `v`, then `G` has at
least `d!` perfect matchings.* Is there such a result?

`main` states that the exceptions are not confined to sporadic small graphs: for every `d ≥ 4` there
are matchable non-simple bipartite multigraphs of every large size, with all degrees at least `d`,
having exactly `d²` (fewer than `d!`) perfect matchings.

Translation choices:
* A bipartite multigraph with sides `{u_0, …, u_{n-1}}` and `{v_0, …, v_{n-1}}` is its matrix of
  edge multiplicities `M : Matrix (Fin n) (Fin n) ℕ` (`M i j` parallel edges between `u_i` and
  `v_j`). A perfect matching needs equal sides, so equal sides lose no matchable graph.
* `deg u_i = ∑ j, M i j` and `deg v_j = ∑ i, M i j`; non-simple means some `M i j ≥ 2`.
* A perfect matching is a set of `n` edges covering every vertex once: a bijection `σ` (`u_i` is
  matched to `v_{σ i}`) together with a choice of one of the `M i (σ i)` parallel edges for each
  `i`. So the number of perfect matchings is `∑ σ, ∏ i, M i (σ i)` (the permanent of `M`); it is
  positive exactly when the multigraph is matchable.
-/

namespace OMA.S_mo_401842

/-- The number of perfect matchings of the bipartite multigraph with multiplicity matrix `M`. -/
def perfectMatchings {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, M i (σ i)

/-- For every `d ≥ 4` and every size bound `N` there is a non-simple bipartite multigraph with sides
of size `n ≥ N`, all degrees at least `d`, and exactly `d² < d!` perfect matchings. -/
theorem main : ∀ d : ℕ, 4 ≤ d → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ M : Matrix (Fin n) (Fin n) ℕ,
    (∀ i, d ≤ ∑ j, M i j) ∧ (∀ j, d ≤ ∑ i, M i j) ∧ (∃ i j, 2 ≤ M i j) ∧
    perfectMatchings M = d ^ 2 ∧ d ^ 2 < d.factorial := by
  sorry

end OMA.S_mo_401842
