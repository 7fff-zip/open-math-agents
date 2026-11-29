import Mathlib

/-!
# Linear intersection number and coloring number

Source: https://mathoverflow.net/questions/199128
Credit: @ivillar

Status: open question (MathOverflow, Dominic van der Zypen, 2015-03-05).

A linear hypergraph is a pair $\pi=(X, L)$ where $X\neq \emptyset$ is a set and
$L\subseteq {\cal P}(X)$ satisfies: $|e|\geq 2$ for $e\in L$, and $|e_1\cap e_2|\leq 1$ for
$e_1\neq e_2 \in L$. The graph $G_\pi$ associated to $\pi$ has vertex set $L$, two distinct
members of $L$ being adjacent when they intersect. For a graph $G$, the linear intersection
number $\ell(G)$ is the least $|X(\pi)|$ over all linear hypergraphs $\pi$ with
$G_\pi \cong G$. Let $\text{col}(G) = \sup\{\delta(H): H\subseteq G\}+1$, where $\delta$ is the
minimal degree. Is there a graph $G$ such that $\text{col}(G) > \ell(G)$?

`main` states that the answer is yes. A disproof shows that no finite graph has this property.

Formalization notes:
* Graphs are finite (the question remarks that the notion is uninteresting for infinite graphs:
  then $\ell(G) = |V(G)|$).
* For a finite graph a finite ground set suffices (each graph has a representation on a finite
  set, and a larger set only increases $|X|$), so $\ell(G)$ is the least `m > 0` such that some
  linear hypergraph on `Fin m` represents `G`. Every finite graph has such a representation
  (take the edges of `G` together with one private point per vertex), so this set is never empty.
* Members of `L` are finite subsets of `Fin m`, and `L` is a `Finset`; the associated graph is
  `SimpleGraph.fromRel` of the intersection relation on the members of `L`.
* $\delta(H) \ge d$ for a nonempty subgraph `H` is stated as `d ≤ (H.neighborSet v).ncard` for
  every vertex `v` of `H`; `coloringNumber G` is one more than the supremum of such `d`.
-/

namespace OMA.S_mo_199128

/-- `L` is a linear hypergraph: every member has at least two points, and two distinct
members share at most one point. -/
def IsLinearHypergraph {X : Type*} [DecidableEq X] (L : Finset (Finset X)) : Prop :=
  (∀ e ∈ L, 2 ≤ e.card) ∧ ∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1

/-- The graph `G_π`: vertices are the members of `L`, two distinct members being adjacent when
they intersect. -/
def assocGraph {X : Type*} [DecidableEq X] (L : Finset (Finset X)) : SimpleGraph L :=
  SimpleGraph.fromRel fun e₁ e₂ => ((e₁ : Finset X) ∩ e₂).Nonempty

/-- The linear intersection number `ℓ(G)`. -/
noncomputable def linearIntersectionNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∃ L : Finset (Finset (Fin m)),
    IsLinearHypergraph L ∧ Nonempty (assocGraph L ≃g G)}

/-- The coloring number `col(G) = sup {δ(H) : H ⊆ G} + 1`. -/
noncomputable def coloringNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sSup {d : ℕ | ∃ H : G.Subgraph, H.verts.Nonempty ∧
    ∀ v ∈ H.verts, d ≤ (H.neighborSet v).ncard} + 1

theorem main : ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    linearIntersectionNumber G < coloringNumber G := by
  sorry

end OMA.S_mo_199128
