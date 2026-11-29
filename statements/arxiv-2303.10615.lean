import Mathlib

/-!
# Counting circuit double covers (Husek and Samal)

Source: https://arxiv.org/abs/2303.10615
Credit: Sudharsan Rajendiran

Conjecture 5 of R. Husek and R. Samal, Counting Circuit Double Covers (arXiv:2303.10615):
every bridgeless cubic graph with `n` vertices has at least `2^(n/2 - 1)` circuit double covers.

Definitions from the paper: a circuit is a connected 2-regular subgraph; a circuit double cover is a
multiset of circuits such that every edge lies in exactly two of its elements (counted with
multiplicity); `ν(G)` is the number of circuit double covers.

Conventions: the paper works with cubic multigraphs (parallel edges allowed, e.g. the three
parallel edges graph), so a graph is given by a finite vertex type `V`, a finite edge type `E` and an
incidence map `ends : E → Sym2 V`; loops are excluded (in a cubic graph a loop forces a bridge).
A subgraph is identified with its edge set `S : Finset E`; it is a circuit iff it is nonempty, every
vertex has degree `0` or `2` in it, and its edges are connected through shared endpoints. The graph is
assumed connected (as implicit in the paper: for disconnected graphs `ν` is multiplicative and the
bound fails, e.g. for two disjoint copies of `K4`). Bridgeless means that deleting any single edge
keeps the graph connected. Since `n` is even for cubic graphs, `n/2 - 1` is natural-number arithmetic.
-/

namespace OMA.S_arxiv_2303_10615

/-- The degree of the vertex `v` in the edge set `S`: the number of edges of `S` incident to `v`. -/
def deg {V E : Type} [DecidableEq V] (ends : E → Sym2 V) (S : Finset E) (v : V) : ℕ :=
  (S.filter fun e => v ∈ ends e).card

/-- The edge set `S` is a circuit: a nonempty connected 2-regular subgraph. -/
def IsCircuit {V E : Type} [DecidableEq V] (ends : E → Sym2 V) (S : Finset E) : Prop :=
  S.Nonempty ∧ (∀ v : V, deg ends S v = 0 ∨ deg ends S v = 2) ∧
    ∀ e ∈ S, ∀ f ∈ S, Relation.ReflTransGen
      (fun e' f' => e' ∈ S ∧ f' ∈ S ∧ ∃ v : V, v ∈ ends e' ∧ v ∈ ends f') e f

/-- A circuit double cover: a multiset of circuits containing every edge exactly twice. -/
def IsCDC {V E : Type} [DecidableEq V] [DecidableEq E] (ends : E → Sym2 V)
    (C : Multiset (Finset E)) : Prop :=
  (∀ S ∈ C, IsCircuit ends S) ∧ ∀ e : E, (C.filter fun S => e ∈ S).card = 2

/-- `ν(G)`: the number of circuit double covers of the multigraph `(V, E, ends)`. -/
noncomputable def nu {V E : Type} [DecidableEq V] [DecidableEq E] (ends : E → Sym2 V) : ℕ :=
  {C : Multiset (Finset E) | IsCDC ends C}.ncard

/-- The multigraph is loopless. -/
def Loopless {V E : Type} (ends : E → Sym2 V) : Prop :=
  ∀ e : E, ¬ (ends e).IsDiag

/-- The multigraph is cubic: every vertex is incident to exactly three edges. -/
def Cubic {V E : Type} [Fintype E] [DecidableEq V] (ends : E → Sym2 V) : Prop :=
  ∀ v : V, deg ends Finset.univ v = 3

/-- The multigraph stays connected after deleting the edges in `D`. -/
def ConnectedWithout {V E : Type} (ends : E → Sym2 V) (D : Set E) : Prop :=
  ∀ u v : V, Relation.ReflTransGen (fun x y => ∃ e : E, e ∉ D ∧ ends e = s(x, y)) u v

theorem main :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (ends : E → Sym2 V),
      Loopless ends → Cubic ends → ConnectedWithout ends ∅ →
      (∀ e : E, ConnectedWithout ends {e}) →
      2 ^ (Fintype.card V / 2 - 1) ≤ nu ends := by
  sorry

end OMA.S_arxiv_2303_10615
