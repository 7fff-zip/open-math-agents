import Mathlib

/-!
# Decomposition of a regular bipartite multigraph into n matchings of size n - 1

Source: https://mathoverflow.net/questions/491333 (Madhusudhan Pittu).

The question, verbatim: Let G = (L, U, E) be a bipartite multigraph with |L| = |U| = n, where
every vertex has degree exactly n-1. Since G is a regular bipartite multigraph of degree n-1, the
Birkhoff-von Neumann theorem implies that its edges can be decomposed into n-1 perfect matchings.
Question: Can the edges of G instead be decomposed into n matchings, each of size n-1, such that
their multiset union equals the edge multiset of G?

Reading. Both sides L and U are taken to be `Fin n` (left vertex `i`, right vertex `j`). As G is
bipartite, every edge joins a left vertex to a right vertex, so the edge multiset of G is a
multiset `E` of pairs `(i, j) : Fin n × Fin n`, holding one copy of `(i, j)` for each of the
parallel edges between `i` and `j`. The degree of the left vertex `i` is the number of edges of
`E` (counted with multiplicity) whose left end is `i`, and likewise for a right vertex `j`; the
hypotheses say that every vertex has degree exactly `n - 1`. A matching is a set of edges no two
of which share an endpoint. Two parallel edges share both endpoints, so a matching holds at most
one copy of each pair and is a finset of pairs. The question asks for `n` matchings
`M 0, ..., M (n - 1)`, each with exactly `n - 1` edges, whose multiset union (the sum of
multisets, so that every edge of G, with its multiplicity, lies in exactly as many of the
matchings as its multiplicity) is `E`.

The statement asserts that the answer is yes, for every `n` and every such `E` (the answer given
in a comment on the question: add a vertex joined to all of U and one joined to all of L,
decompose the resulting `n`-regular multigraph into `n` perfect matchings, and delete the two new
vertices). For `n = 0` there are no vertices and the claim is trivially true. The connection to the
Ryser-Brualdi-Stein conjecture is only an approach mentioned in the question and is not stated.
-/

namespace OMA.S_mo_491333

/-- A set `S` of edges between the left side `Fin n` and the right side `Fin n` is a matching:
two edges of `S` that share their left end or their right end are equal. -/
def IsMatching {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, (e.1 = f.1 ∨ e.2 = f.2) → e = f

/-- Every bipartite multigraph with `n` vertices on each side, all of degree `n - 1`, given by
its edge multiset `E`, is the multiset union of `n` matchings of size `n - 1`. -/
theorem main : ∀ (n : ℕ) (E : Multiset (Fin n × Fin n)),
    (∀ i : Fin n, E.countP (fun e => e.1 = i) = n - 1) →
    (∀ j : Fin n, E.countP (fun e => e.2 = j) = n - 1) →
    ∃ M : Fin n → Finset (Fin n × Fin n),
      (∀ t, IsMatching (M t) ∧ (M t).card = n - 1) ∧ ∑ t, (M t).val = E := by
  sorry

end OMA.S_mo_491333
