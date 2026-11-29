import Mathlib

/-!
# Are there two-sided $\varepsilon$-expanders with independent sets of size $(1-\varepsilon)n$?

Source: https://mathoverflow.net/questions/185882
Credit: @Aryan-Poonacha

The question quotes an exercise from Terence Tao's notes on expander graphs
(https://terrytao.wordpress.com/2011/12/02/245b-notes-1-basic-theory-of-expander-graphs/):
let `G` be a `k`-regular graph on `n` vertices that is a two-sided `ε`-expander for some
`n > k ≥ 1` and `ε > 0`; then any independent set in `G` has cardinality at most `(1 - ε) n`.
It asks whether this bound is tight. As in the title of the question, this is read as: is there
such a graph with an independent set of cardinality `(1 - ε) n`? That existence claim is `main`.

The conventions are those of Tao's notes. Graphs are finite, undirected, without loops or
multiple edges (`SimpleGraph`). The eigenvalues of the real symmetric adjacency matrix are listed
with multiplicity in decreasing order `λ_1 ≥ … ≥ λ_n`. A `k`-regular graph is a two-sided
`ε`-expander when `λ_2 ≤ (1 - ε) k` and `λ_n ≥ -(1 - ε) k`.
-/

namespace OMA.S_mo_185882

/-- `eig G i` is `λ_i` for `1 ≤ i ≤ n`: the `i`-th largest eigenvalue, counted with
multiplicity, of the adjacency matrix of `G` (Mathlib lists them in decreasing order). -/
noncomputable def eig {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : ℕ) : ℝ :=
  if h : i - 1 < Fintype.card V then (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨i - 1, h⟩ else 0

/-- `G` is a `k`-regular two-sided `ε`-expander: `λ_2 ≤ (1 - ε) k` and `λ_n ≥ -(1 - ε) k`,
where `n` is the number of vertices. -/
def IsTwoSidedExpander {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (ε : ℝ) : Prop :=
  G.IsRegularOfDegree k ∧ eig G 2 ≤ (1 - ε) * k ∧ -((1 - ε) * k) ≤ eig G (Fintype.card V)

theorem main :
    ∃ (n k : ℕ) (ε : ℝ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      n > k ∧ k ≥ 1 ∧ ε > 0 ∧ IsTwoSidedExpander G k ε ∧
        ∃ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) ∧ (S.card : ℝ) = (1 - ε) * n := by
  sorry

end OMA.S_mo_185882
