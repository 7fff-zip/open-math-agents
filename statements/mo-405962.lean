import Mathlib

/-!
# Generating short Hamilton cycles from complete graphs

Source: https://mathoverflow.net/questions/405962
Credit: @koolkao

## The problem (as the source states it)

Let $G(V,E)$ be a complete symmetric graph without self-loops or parallel edges; depending on the
context the edges may however be interpreted as a pair of antiparallel arcs of equal weight.
A vertex disjoint cycle cover is the set of arcs $\lbrace (i,\delta^{-1}(i))\rbrace\subseteq E$
where $i$ denotes the vertex with label $i$ and $\delta^{-1}(i)$ is the vertex with the label that
is mapped to position $i$ by a derangement $\delta$ of the vertex labels.

Questions: is it guaranteed that we will eventually encounter a Hamilton cycle if we repeatedly

* calculate a vertex disjoint cycle cover $C$ without pairs of antiparallel arcs of $G$,
* delete from $G$ an edge $e$ that is randomly selected from $C$ among the edges such that
  $G\setminus e$ still contains a vertex disjoint cycle cover without pairs of antiparallel arcs.

(A clarifying comment by the asker: encounter means that one of the generated vertex disjoint
cycle covers is a Hamilton cycle. The second question, about a TSP heuristic, is only asked in case
the answer is yes, and is not formalized.)

## Formalization notes

* Vertices are `Fin n`; the current graph is a `SimpleGraph (Fin n)`, the start is the complete
  graph `⊤`. An edge is read as the pair of antiparallel arcs, as the source allows.
* A cover is given by the permutation `σ = δ⁻¹` (as `δ` ranges over the derangements, so does
  `δ⁻¹`); its arcs are `(i, σ i)`. `IsCover G σ` says: `σ` is a derangement (`σ i ≠ i`), it has no
  pair of antiparallel arcs (`σ (σ i) ≠ i`, i.e. no 2-cycle), and every arc is an edge of `G`.
* A run of the procedure is recorded by graphs `G k` and covers `σ k`, `k ≤ m` (`IsRun`):
  `G 0 = ⊤`; `σ k` is a cover of `G k`; `G (k+1)` is `G k` minus one edge `s(i, σ k i)` of the
  current cover; the requirement that the deleted edge leave a graph with a cover is met because
  `σ (k+1)` is a cover of `G (k+1)`. The run stops at step `m` exactly when the procedure cannot
  continue: no edge of the current cover `σ m` can be deleted so that a cover remains. (Every run
  stops, since edges are only removed.)
* The cover `σ k` is a Hamilton cycle iff its arcs form one cycle through all vertices, i.e. `σ k`
  is a cycle permutation whose support is all of `Fin n`; since `σ k` is a derangement its support
  is everything, so this is `(σ k).IsCycle`.
* The cover computation and the random choice of the edge are not specified. Since there are only
  finitely many choices, each made with positive probability, it is guaranteed to meet a Hamilton
  cycle iff every admissible run meets one. `main` states that the answer is no: not every run
  contains a Hamilton cycle cover.
* We require `3 ≤ n`: for `n = 0` the empty permutation is a vacuous cover of the empty graph and is
  not a cycle, which would make the claim fail for a trivial reason; for `n = 1, 2` there is no
  cover at all.
-/

namespace OMA.S_mo_405962

/-- `σ` gives a vertex disjoint cycle cover of `G` without pairs of antiparallel arcs: the arcs
are `(i, σ i)`. -/
def IsCover {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, σ i ≠ i ∧ σ (σ i) ≠ i ∧ G.Adj i (σ i)

/-- A complete run of the procedure of length `m`, starting from the complete graph. -/
def IsRun {n : ℕ} (m : ℕ) (G : ℕ → SimpleGraph (Fin n)) (σ : ℕ → Equiv.Perm (Fin n)) : Prop :=
  G 0 = ⊤ ∧
  (∀ k ≤ m, IsCover (G k) (σ k)) ∧
  (∀ k < m, ∃ i, G (k + 1) = (G k).deleteEdges {s(i, σ k i)}) ∧
  (∀ i, ¬ ∃ τ, IsCover ((G m).deleteEdges {s(i, σ m i)}) τ)

/-- The answer is no: some run never produces a Hamilton cycle. -/
theorem main : ¬ ∀ (n m : ℕ) (G : ℕ → SimpleGraph (Fin n)) (σ : ℕ → Equiv.Perm (Fin n)),
    3 ≤ n → IsRun m G σ → ∃ k ≤ m, (σ k).IsCycle := by
  sorry

end OMA.S_mo_405962
