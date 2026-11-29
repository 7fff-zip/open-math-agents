import Mathlib

/-!
# Complete graph invariant based on integer programming?

Source: https://mathoverflow.net/questions/377955

The question (asked 2 December 2020): let `G` be a graph, possibly directed, of order `n` with
adjacency matrix `A_G`. Let `P` be a matrix of variables `x_{i,j}`, with the linear integer
constraints that make `P` a permutation matrix: the `x_{i,j}` are non-negative and each row and
each column sums to `1`. Define `f(i,j) = 2^(i n + j)` and `B = P A_G`, and take the optimization
problem `F(G) = minimize ∑_{0 ≤ i,j ≤ n-1} f(i,j) B[i,j]`. *Is the above integer linear program
complete graph invariant, i.e. `F(G)=F(H)` iff `G,H` are isomorphic?*

Conventions:
* The vertices are `0, ..., n-1` (`Fin n`); row `i` and column `j` of a matrix are counted from
  `0`, as in `f(i,j) = 2^(i n + j)`. The `(i, j)` entry of `A_G` is `1` when `G` has an edge from
  `i` to `j` and `0` otherwise.
* A graph, possibly directed, is a `Digraph (Fin n)` without loops. An undirected graph is the
  digraph with a symmetric adjacency relation, so stating the claim for all loopless digraphs
  covers both kinds of graph.
* The feasible points of the program are the matrices `P` with entries in `ℕ` (non-negative
  integers) whose rows and columns all sum to `1`. These are exactly the permutation matrices:
  each row holds a single `1`, and the column sums make the positions of these `1`s a bijection.
  `F G` is the least value of the objective over the feasible points (the identity matrix is one).
* Graphs are compared when they have the same order `n` (for different orders the question is
  trivially false: edgeless graphs of every order have `F = 0`).
* `G` and `H` are isomorphic when some bijection `σ` of the vertices satisfies: `G` has an edge
  from `i` to `j` iff `H` has an edge from `σ i` to `σ j`.

`main` states the claim in the affirmative. The asker added that experiments on small graphs show
the approach `B = P A_G` does not work, so `main` is expected to be false.

Not stated here: the follow-up question whether one can take `B = P A_G P^T` instead (a quadratic
integer program), which defines a different invariant.
-/

namespace OMA.S_mo_377955

open Finset Matrix

/-- The adjacency matrix `A_G` of a digraph `G` on the vertices `0, ..., n-1`: the `(i, j)` entry
is `1` if `G` has an edge from `i` to `j` and `0` otherwise. -/
noncomputable def adjMat {n : ℕ} (G : Digraph (Fin n)) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => by classical exact if G.Adj i j then 1 else 0

/-- The constraints of the integer program: `P` has non-negative integer entries and every row and
every column of `P` sums to `1`. -/
def Feasible {n : ℕ} (P : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  (∀ i, ∑ j, P i j = 1) ∧ ∀ j, ∑ i, P i j = 1

/-- The objective `∑_{0 ≤ i,j ≤ n-1} f(i,j) B[i,j]` with `f(i,j) = 2^(i n + j)` and `B = P A`. -/
def objective {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, 2 ^ ((i : ℕ) * n + (j : ℕ)) * (P * A) i j

/-- `F(G)`, the optimal value of the integer program: the least objective value over the feasible
points. -/
noncomputable def F {n : ℕ} (G : Digraph (Fin n)) : ℕ :=
  sInf {v | ∃ P : Matrix (Fin n) (Fin n) ℕ, Feasible P ∧ objective (adjMat G) P = v}

/-- `G` and `H` are isomorphic. -/
def Isomorphic {n : ℕ} (G H : Digraph (Fin n)) : Prop :=
  ∃ σ : Fin n ≃ Fin n, ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)

/-- The question of mo-377955, in the affirmative: for graphs (possibly directed, without loops)
of the same order, `F(G) = F(H)` if and only if `G` and `H` are isomorphic. -/
theorem main : ∀ (n : ℕ) (G H : Digraph (Fin n)), (∀ i, ¬ G.Adj i i) → (∀ i, ¬ H.Adj i i) →
    (F G = F H ↔ Isomorphic G H) := by
  sorry

end OMA.S_mo_377955
