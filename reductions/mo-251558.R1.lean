import OMAStatements.S_mo_251558
import Mathlib

-- Reduction mo-251558.R1 of A conjecture on longest paths in a bipartite+path graph
-- Credit: @oceancheol
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The parity case, and what is left

This file does not prove the conjecture. It splits it into a case that a parity argument settles
and the case that stays open.

Let `B` be the graph `G` minus the edges of the path `P`. By hypothesis every edge of `B` joins a
vertex of `P` to a vertex outside `P`.

* `H1` is the parity case: every connected component of `B` that contains neither `s` nor `t`
  contains an even number of vertices of `P`. It covers, for instance, the case where `B` is
  connected, and the case where `B` has two components, one with `s` and one with `t`.
  It follows from a lollipop argument in the style of Thomason (1978): inside each component the
  parities of the degrees can be corrected along walks, and in the resulting subgraph the number
  of `s`-`t` paths through all vertices of `P` is even, so there is one other than `P`; it is
  longer because `P` has no chords. The use of Thomason's theorem for this conjecture when the
  degrees already have the right parities is pointed out in an answer to the MathOverflow
  question; `H1` is a version with the hypothesis on components. A Lean proof of `H1` exists and
  is sent as the proof of step `mo-251558.R1.H1`.
* `H2` is the rest, and it is open: some component of `B` contains neither `s` nor `t` and
  contains an odd number of vertices of `P`. A typical instance is a vertex outside `P` with
  exactly three neighbours, none of which has another neighbour outside `P`. Parity alone does
  not decide this case. For 2-connected cubic graphs the conjecture follows from a theorem of
  C. Li and F. Liu (arXiv:2406.07942, Theorem 1.4: a longest path between two vertices of such a
  graph has an internal vertex all of whose neighbours lie on the path), which is the cubic case
  of a conjecture of X. Zhan and is proved with a lemma of Thomassen (1997) and the theorem of
  Fleischner and Stiebitz on cycles plus triangles. According to a comment of the asker, the
  conjecture arose from Thomassen's conjecture that every longest cycle of a 3-connected graph
  has a chord.

`main` is the case distinction.
-/

namespace OMA.R_mo_251558_R1

/-- The parity case. With `B` the graph `G` minus the edges of `P`: every connected component of
`B` that contains neither `s` nor `t` contains an even number of vertices of `P`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
    G.Connected → G.minDegree = 3 → P.IsPath →
    (∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →
    (∀ x, ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x s →
      ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x t →
      Even {y | y ∈ P.support ∧ (G.deleteEdges {e | e ∈ P.edges}).Reachable x y}.ncard) →
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length

/-- The remaining case. Some connected component of `B` (the component of `x`) contains neither
`s` nor `t` and contains an odd number of vertices of `P`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
    G.Connected → G.minDegree = 3 → P.IsPath →
    (∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →
    (∃ x, ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x s ∧
      ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x t ∧
      Odd {y | y ∈ P.support ∧ (G.deleteEdges {e | e ∈ P.edges}).Reachable x y}.ncard) →
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length

theorem main : H1 → H2 → type_of% @OMA.S_mo_251558.main := by
  intro h1 h2 V _ _ G _ s t P hconn hdeg hP hbip
  by_cases hpar : ∀ x, ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x s →
      ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x t →
      Even {y | y ∈ P.support ∧ (G.deleteEdges {e | e ∈ P.edges}).Reachable x y}.ncard
  · exact h1 V G s t P hconn hdeg hP hbip hpar
  · refine h2 V G s t P hconn hdeg hP hbip ?_
    by_contra hcon
    apply hpar
    intro x hxs hxt
    by_contra hodd
    exact hcon ⟨x, hxs, hxt, Nat.not_even_iff_odd.mp hodd⟩

end OMA.R_mo_251558_R1
