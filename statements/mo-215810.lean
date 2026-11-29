import Mathlib

/-!
# An inequality from the 'Interlacing-1' paper

Source: https://mathoverflow.net/questions/215810/an-inequality-from-the-interlacing-1-paper
Credit: @xor2k

The question (MathOverflow 215810) refers to the paper of Marcus, Spielman and Srivastava,
Interlacing families I (Annals of Mathematics 182 (2015)), and reads:
  For the argument to work one seems to need that for the symmetric $\pm 1$ signing adjacency
  matrix of the graph, $A_s$, it holds that,
  $$max-root( \sum_{s \in \{0,1\}^m } det(xI - A_s ) ) \leq
    max-root(\mathbb{E}_{s \in \{0,1\}^m} [det(xI-A_s)]) $$
  But why should this inequality be true?

What is stated: the displayed inequality, for every finite simple graph. The remarks of the post
on the matching polynomial and on Lemma 4.2 of the paper are not stated.

Where it is settled: the page has no answer post. The inequality holds with equality, because
the expectation is the sum multiplied by the positive constant `2^(-m)`, so both polynomials
have the same roots.

Reading choices:
* The graph is a finite simple graph `G` on a vertex type `V`; its `m` edges are the elements
  of `G.edgeSet`, and a point `s` of `{0,1}^m` is a function `s : G.edgeSet → Fin 2`.
* The signed adjacency matrix `A_s` has entry `(-1)^(s e)` at `(u, v)` when `u v` is the edge
  `e`, and `0` when `u` and `v` are not adjacent (in particular on the diagonal); it is real and
  symmetric.
* `det(xI - A_s)` is the characteristic polynomial `Matrix.charpoly (A_s)` in `ℝ[X]`.
* The expectation is over the uniform distribution on `{0,1}^m`: the sum divided by `2^m`,
  written as `(Fintype.card (G.edgeSet → Fin 2) : ℝ)⁻¹ • sum`.
* `max-root p` is the largest real root of `p`, as an element of `WithBot ℝ`
  (`p.roots.toFinset.max`); it is `⊥` if `p` has no real root (or `p = 0`).
-/

namespace OMA.S_mo_215810

/-- The signed adjacency matrix of `G` for the signing `s`: entry `(-1)^(s e)` on the edge `e`,
zero elsewhere. -/
noncomputable def signedAdj {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : G.edgeSet → Fin 2) : Matrix V V ℝ :=
  fun u v => if h : G.Adj u v then (-1 : ℝ) ^ (s ⟨s(u, v), (G.mem_edgeSet).2 h⟩ : ℕ) else 0

/-- The largest real root of a real polynomial (`⊥` if there is none). -/
noncomputable def maxRoot (p : Polynomial ℝ) : WithBot ℝ :=
  p.roots.toFinset.max

/-- The max-root of the sum of the characteristic polynomials of all signings is at most the
max-root of their average. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      maxRoot (∑ s : G.edgeSet → Fin 2, (signedAdj G s).charpoly) ≤
        maxRoot ((Fintype.card (G.edgeSet → Fin 2) : ℝ)⁻¹ •
          ∑ s : G.edgeSet → Fin 2, (signedAdj G s).charpoly) := by
  sorry

end OMA.S_mo_215810
