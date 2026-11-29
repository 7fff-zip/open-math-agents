import Mathlib

/-!
# Multiplicities of the Laplacian eigenvalues of a graph

Source: https://mathoverflow.net/questions/370748
Credit: @koolkao

## The problem (as the source states it)

Let $\lambda^G_1 > \lambda^G_2 > \dots$ be the eigenvalues of the Laplacian matrix of a graph $G$
on $n$ vertices. Let $\mu(G)$ be the composition $a_1,\dots,a_k$ of $n$ where $a_i$ is the
multiplicity of $\lambda^G_i$. Is $\mu$ surjective as a map from (finite) simple graphs to integer
compositions?

## Formalization notes

* A composition of `n` with `k` parts is a function `a : Fin k → ℕ` with every `a i > 0`; its sum
  `∑ i, a i` is `n`, and the graph lives on the vertex type `Fin n`.
* The Laplacian is Mathlib's `SimpleGraph.lapMatrix ℝ` (degree matrix minus adjacency matrix).
* The distinct eigenvalues and their multiplicities are read off the characteristic polynomial:
  `μ(G) = a` means there are reals `ev 0 > ev 1 > ... > ev (k-1)` (a strictly antitone
  `ev : Fin k → ℝ`) with `charpoly (lapMatrix G) = ∏ i, (X - ev i) ^ (a i)`. Since the
  `ev i` are distinct and every `a i > 0`, this says exactly that the eigenvalues of the Laplacian
  are `ev 0, ..., ev (k-1)`, in decreasing order, with algebraic multiplicities `a 0, ..., a (k-1)`.
  The Laplacian is real symmetric, so algebraic and geometric multiplicities agree.
* The question is yes/no; the answer in the thread (Martin Rubey: add isolated vertices and take
  complements, by induction) is yes, so `main` states surjectivity: every composition is `μ(G)`
  for some simple graph `G`.
* `k = 0` (the empty composition of `0`, realized by the graph on no vertices, whose
  characteristic polynomial is `1`) is included; it is trivially true and does not change the
  question.
-/

namespace OMA.S_mo_370748

open Polynomial

/-- Every integer composition is the multiplicity composition of the Laplacian spectrum of some
simple graph. -/
theorem main : ∀ (k : ℕ) (a : Fin k → ℕ), (∀ i, 0 < a i) →
    ∃ (G : SimpleGraph (Fin (∑ i, a i))) (_ : DecidableRel G.Adj) (ev : Fin k → ℝ),
      StrictAnti ev ∧ (G.lapMatrix ℝ).charpoly = ∏ i, (X - C (ev i)) ^ (a i) := by
  sorry

end OMA.S_mo_370748
