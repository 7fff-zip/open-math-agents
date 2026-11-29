import Mathlib

/-!
# Directed version of this lemma

Source: https://mathoverflow.net/questions/389113
Credit: @timlantin

Status: REFUTED on the source page. Louis D's answer (https://mathoverflow.net/a/389155, 2021-04-02)
gives the counterexample: a complete bipartite graph with all edges oriented from one side to the
other. This file states the positive claim the question asks for; the claim is false.

## What the source says (verbatim)

The undirected lemma it starts from (Letzter):

> Lemma 0: For every graph $G$, there exist two disjoint sets $U,W\subseteq V(G)$ of equal size,
> such that there are no edges between them and $G\setminus(U\cup W)$ has a Hamilton path.

The two directed candidates:

> I'd like to have a similar result, but for directed graphs, something similar to:
> "Naive Tentative Lemma": For every directed graph $D$, there exists two disjoint sets
> $U,W\subseteq V(D)$ of equal size, such that there are no edges between them and
> $D\setminus(U\cup W)$ has a Hamilton (directed) path.

> My idea would be to prove something along the lines of:
> "Realistic Tentative Lemma:" For every directed graph $D$, there exists three disjoint sets
> $U,W,F\subseteq V(D)$, where $U$ and $W$ are of equal size, and $|F|\leq \gamma n$ for some small
> $\gamma$, such that there are no edges between $U$ and $W$ and $D∖(U\cup W \cup F)$ has a
> Hamilton (directed) path.

The closing ask:

> I don't really know how i would go about bounding $|F|$, which i would like to be small, or if
> there's a more clever way to go about this, or maybe another algorithm that would net something
> similar to the "Naive Tentative Lemma" from the get-go.

The answer (Louis D):

> I don't think there can be any version of your Naive Tentative Lemma or even the Realistic
> Tentative Lemma because of a complete bipartite graph with all edges oriented from one side to
> the other.

## Which claim is stated, and why

The author calls the first candidate naive and says the thing they want to prove is the
Realistic Tentative Lemma, so `main` states the Realistic one. It contains the Naive one as the
special case `γ = 0` (then `F = ∅`), so refuting `main` refutes both.

Reading choices, each one flagged:

* `γ` is a constant chosen before the digraph (the source says "for some small γ", and `n` is the
  number of vertices of `D`). The source gives no threshold for "small". `main` asks only for
  `γ < 1/2`, the most generous threshold I can justify: any stricter reading of "small"
  (`γ < c` with `c ≤ 1/2`) is a stronger claim and so is refuted along with this one. The bound
  `1/2` is where the bipartite counterexample stops working (it forces `|F| ≥ n/2 - 2`).
  No sign condition on `γ` is imposed; a negative `γ` cannot help, since `|F| ≥ 0`.
* "directed graph" is Mathlib's `Digraph V` on a finite vertex type: an arbitrary relation `Adj`,
  so loops and 2-cycles are allowed. The counterexample is loopless with no 2-cycles, so the claim
  restricted to oriented graphs fails too.
* "no edges between U and W" means none in either direction.
* "D ∖ (U ∪ W ∪ F) has a Hamilton (directed) path": there is a list `l` of vertices, without
  repetition, whose members are exactly the vertices outside `U ∪ W ∪ F`, and such that every
  consecutive pair `x, y` of `l` satisfies `D.Adj x y` (`List.IsChain D.Adj l`).
  The EMPTY list and one-vertex lists count as paths. This follows the source: the proof of
  Lemma 0 starts from `P = ∅`, and Lemma 0 applied to the graph with no vertices needs the empty
  path. Allowing them only makes the claim weaker, hence the refutation stronger.
* The three sets are pairwise disjoint, as in "three disjoint sets".
-/

namespace OMA.S_mo_389113

theorem main : ∃ γ : ℝ, γ < 1 / 2 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V),
      ∃ U W F : Finset V,
        Disjoint U W ∧ Disjoint U F ∧ Disjoint W F ∧
        U.card = W.card ∧
        (F.card : ℝ) ≤ γ * (Fintype.card V : ℝ) ∧
        (∀ u ∈ U, ∀ w ∈ W, ¬ D.Adj u w ∧ ¬ D.Adj w u) ∧
        ∃ l : List V, l.Nodup ∧ (∀ v, v ∈ l ↔ v ∉ U ∧ v ∉ W ∧ v ∉ F) ∧
          List.IsChain D.Adj l := by
  sorry

end OMA.S_mo_389113
