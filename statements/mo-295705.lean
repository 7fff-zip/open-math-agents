import Mathlib

/-!
# Combinatorial optimization problem for bipartite graphs

Source: https://mathoverflow.net/questions/295705
Credit: @koolkao

## The problem (as the source states it)

Let $G(V_1 \cup V_2, E)$ be a simple bipartite graph having $n$ vertices and $m$ edges, such that
$|V_1| = |V_2|$. For a node $i$ write $d_i$ for its degree. How can we prove that, if
$m \le \frac{|V_1||V_2|}{2} = \frac{n^2}{8}$, then
$$\sum_{(i,j) \in E,\ i \in V_1,\ j \in V_2} (d_i + d_j) \le (1 - c)\, n\, m,$$
where $c$ is a positive constant (bounded away from zero)? Additionally, find the best value of
$c$ for which the inequality holds.

## Formalization notes

* A simple bipartite graph with sides `V₁`, `V₂` is given by its edge set `E ⊆ V₁ × V₂`; each edge
  is the pair `(i, j)` with `i ∈ V₁`, `j ∈ V₂`, so the sum runs over the edges, each counted once
  (as the source's clarifying comment asks). `n = |V₁| + |V₂|` and `m = |E|`.
* The degree of `i ∈ V₁` is the number of edges `(i, j) ∈ E`, and the degree of `j ∈ V₂` is the
  number of edges `(i, j) ∈ E`.
* The source asks for a constant `c > 0` that works for all such graphs, and for the best such
  constant (the question says "minimum value", but the inequality only gets weaker as `c`
  decreases, so the optimal constant is the largest admissible one). `main` states that the set
  of admissible `c` has greatest element `1/4`: the inequality holds for every graph with
  `c = 1/4`, and fails for some graph whenever `c > 1/4`. This is the value given in the
  comments on the question (and Lemma 2 of Cheng–Guo–Zhang–Du, Discrete Math. 309 (2009)).
-/

namespace OMA.S_mo_295705

/-- The constant `c` is admissible: the inequality holds for every simple bipartite graph with
two sides of the same size and at most `|V₁||V₂|/2` edges. -/
def Admissible (c : ℝ) : Prop :=
  ∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (E : Finset (V₁ × V₂)),
    Fintype.card V₁ = Fintype.card V₂ →
    (E.card : ℝ) ≤ (Fintype.card V₁ * Fintype.card V₂ : ℝ) / 2 →
    (∑ e ∈ E, (((E.filter fun f => f.1 = e.1).card + (E.filter fun f => f.2 = e.2).card : ℕ) : ℝ))
      ≤ (1 - c) * (Fintype.card V₁ + Fintype.card V₂ : ℝ) * E.card

/-- The best constant is `c = 1/4`. -/
theorem main : IsGreatest {c : ℝ | 0 < c ∧ Admissible c} (1 / 4) := by
  sorry

end OMA.S_mo_295705
