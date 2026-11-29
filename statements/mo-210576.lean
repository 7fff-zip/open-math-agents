import Mathlib

/-!
# MathOverflow 210576: P_3-factors of 3-connected cubic graphs

Source: https://mathoverflow.net/questions/210576
Credit: Sudharsan Rajendiran

It is known that a 3-regular, 3-connected graph on `4k` vertices has a `P_4`-factor. The question
(2015) asks whether every 3-regular, 3-connected simple graph on `3k` vertices has a `P_3`-factor, a
spanning subgraph all of whose components are paths on 3 vertices (reported open as of 2011 in
Akiyama and Kano's book on factors). We state the affirmative answer.

Conventions: `G` is a `SimpleGraph` on a finite type `V`; 3-regular is `G.IsRegularOfDegree 3`;
3-connected means `V` has at least 4 vertices and deleting any set of at most 2 vertices leaves a
connected induced subgraph. A `P_3`-factor is given by a finite set `T` of triples `(a,b,c)` with
`a - b - c` a path in `G` (`a ≠ c`) such that every vertex lies in exactly one triple of `T`.
-/

namespace OMA.S_mo_210576

/-- `G` is 3-connected: at least 4 vertices, and removing at most 2 vertices keeps it connected. -/
def ThreeConnected {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧
    ∀ X : Finset V, X.card ≤ 2 → (G.induce ((X : Set V)ᶜ)).Connected

/-- `G` has a `P_3`-factor: the vertices split into triples each spanning a path `a - b - c`. -/
def HasP3Factor {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ T : Set (V × V × V),
    (∀ t ∈ T, G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ t.1 ≠ t.2.2) ∧
    ∀ v : V, ∃! t, t ∈ T ∧ (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2)

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → ThreeConnected G → 3 ∣ Fintype.card V → HasP3Factor G := by
  sorry

end OMA.S_mo_210576
