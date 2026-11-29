import Mathlib

/-!
# Shrinking a hypergraph to a graph with identical chromatic number

Source: https://mathoverflow.net/questions/393075
(Dominic van der Zypen, 2021, CC BY-SA 4.0)

The question, verbatim:

Let H = (V, E) be a hypergraph. A coloring is a map c : V → κ where κ ≠ ∅ is a
cardinal, and the restriction c↾e : e → κ is non-constant for every e ∈ E with
|e| > 1. The chromatic number of H is the smallest cardinal κ such that there is a
coloring c : V → κ.

If S ⊆ V, we let Gr_H(S) = (S, E|_S) be the graph on S having the edge set
E|_S = {{s,t} : s ≠ t ∈ S ∧ (∃ e ∈ E(H) (s,t ∈ e))}.

Question. If H = (V, E) is a hypergraph such that E ≠ ∅ and |e| > 1 for all
e ∈ E, is there S ⊆ V with the following properties?
1. |S ∩ e| ≤ 2 for all e ∈ E, and
2. χ(Gr_H(S)) = χ(H).

Formalisation notes.
* `main` states the affirmative answer for every hypergraph: the vertex set is an
  arbitrary type `V` (of any universe `u`, so V may be infinite) and the edge set is an
  arbitrary family `E : Set (Set V)` of subsets of V (edges may be infinite).
* Sizes |e| and |S ∩ e| are `Set.encard`, which is the exact cardinality for finite
  sets and ⊤ for infinite ones; since they are only compared with 1 and 2, this is the
  same as comparing the cardinal numbers.
* `IsColoring E c` says that c is non-constant on every edge with more than one
  element, i.e. some two points of the edge get different colors.
* `chromaticNumber E` is the cardinal from the question: the infimum (in
  `Cardinal.{u}`, which is well ordered) of the nonzero cardinals κ for which some
  type C with `Cardinal.mk C = κ` carries a coloring c : V → C. Coloring into a type of
  cardinality κ is the same as coloring into the cardinal κ itself. The set is never
  empty (the identity of V is a coloring; for empty V every map is one), so this is a
  minimum. For empty V its value is 1, matching κ ≠ ∅.
* `grEdges E S` is the edge set E|_S of Gr_H(S), as a family of two-element subsets of
  the vertex type `S`. A graph is the hypergraph with these two-element edges, and a
  coloring of it in the sense of the question is exactly a proper vertex coloring, so
  χ(Gr_H(S)) is `chromaticNumber (grEdges E S)`, computed with the same definition.
-/

namespace OMA.S_mo_393075

universe u

/-- `c` is a coloring of the hypergraph with edge set `E`: it is non-constant on every
edge with more than one element. -/
def IsColoring {V : Type u} {C : Type u} (E : Set (Set V)) (c : V → C) : Prop :=
  ∀ e ∈ E, 1 < e.encard → ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

/-- The chromatic number of the hypergraph with vertex type `V` and edge set `E`: the least
nonzero cardinal κ such that there is a coloring into a type of cardinality κ. -/
noncomputable def chromaticNumber {V : Type u} (E : Set (Set V)) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | κ ≠ 0 ∧
    ∃ (C : Type u) (c : V → C), Cardinal.mk C = κ ∧ IsColoring E c}

/-- The edge set E|_S of the graph Gr_H(S) on the vertex set `S`: the pairs {s, t} of
distinct points of S lying together in some edge of `E`. -/
def grEdges {V : Type u} (E : Set (Set V)) (S : Set V) : Set (Set S) :=
  {f | ∃ s t : S, s ≠ t ∧ (∃ e ∈ E, (s : V) ∈ e ∧ (t : V) ∈ e) ∧ f = {s, t}}

/-- The affirmative answer to the question: every hypergraph with a nonempty edge set and
all edges of size greater than one has a set S of vertices meeting every edge in at most
two points such that χ(Gr_H(S)) = χ(H). -/
theorem main : ∀ (V : Type u) (E : Set (Set V)), E ≠ ∅ → (∀ e ∈ E, 1 < e.encard) →
    ∃ S : Set V, (∀ e ∈ E, (S ∩ e).encard ≤ 2) ∧
      chromaticNumber (grEdges E S) = chromaticNumber E := by
  sorry

end OMA.S_mo_393075
