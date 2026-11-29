import Mathlib

/-!
# Graphs whose complement has at most n - 3 edges admit two distinct eigenvalues

Source: https://arxiv.org/abs/2411.12917
Credit: Sudharsan Rajendiran

For a simple graph `G` on `n` vertices, `S(G)` is the set of real symmetric `n × n` matrices whose
off-diagonal entry `(i, j)` is nonzero exactly when `i` and `j` are adjacent in `G` (diagonal entries
are free), and `q(G)` is the minimum number of distinct eigenvalues of a matrix in `S(G)`.
The paper (Graphs with Bipartite Complement that Admit Two Distinct Eigenvalues) proves that
`q(G) = 2` whenever the complement of `G` has at most `⌊n/2⌋ - 1` edges, and conjectures that any
`G` whose complement has at most `n - 3` edges satisfies `q(G) = 2`.

Conventions: vertices are `Fin n`; the distinct eigenvalues of a real matrix `A` are its spectrum
`spectrum ℝ A` in the `ℝ`-algebra of matrices, counted with `Set.ncard`; `q G` is the infimum
`sInf` of these counts over `S(G)` (`S(G)` is nonempty, e.g. it contains the adjacency matrix). The
number of edges of the complement is `Nat.card Gᶜ.edgeSet`, and the hypothesis
`e(complement) ≤ n - 3` is written `e(complement) + 3 ≤ n`.
-/

namespace OMA.S_arxiv_2411_12917

/-- `S(G)`: real symmetric matrices whose off-diagonal entry `(i, j)` is nonzero exactly when
`i` and `j` are adjacent in `G`; the diagonal is arbitrary. -/
def S {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | A.IsSymm ∧ ∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)}

/-- `q(G)`: the minimum number of distinct (real) eigenvalues of a matrix in `S(G)`. -/
noncomputable def q {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ A ∈ S G, (spectrum ℝ A).ncard = k}

theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Nat.card Gᶜ.edgeSet + 3 ≤ n → q G = 2 := by
  sorry

end OMA.S_arxiv_2411_12917
