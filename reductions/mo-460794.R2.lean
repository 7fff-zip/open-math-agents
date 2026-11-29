import OMAStatements.S_mo_460794
import Mathlib

-- Reduction mo-460794.R2 of Do uniquely Hamiltonian graphs have cycles of a sufficiently long length?
-- Credit: @t1c1
-- Author: Thomas Ciszek

/-!
# Even vertices are optional

A cycle that uses `k` chords and misses `t` vertices has weight `n - t + k`.

Parity theorem (Cameron and Thomassen, Cycles containing all the odd-degree vertices, J. Combin.
Theory Ser. B 143 (2020)). In a graph that is not eulerian, through any edge an even number of
cycles pass through every vertex of odd degree. Thomason's theorem is the case in which every
degree is odd. It can be proved by Thomason's lollipop argument with two more moves: a path may be
extended by a new vertex, and its last vertex may be dropped when that vertex has even degree.

Apply it to a spanning subgraph `G'` that contains the Hamiltonian cycle `C`. Besides `C` there is
a second cycle through `s x` that misses only vertices of even degree. If no two even vertices are
consecutive on `C`, each missed vertex forces a chord at both of its neighbours on `C`; if moreover
no chord of `G'` joins two such neighbours, these chords are distinct, so a cycle that misses `j`
vertices uses at least `2 j` chords and has weight at least `n + j`.

* `H1` is this case. It contains the case of at most one even vertex (reduction R1, which goes
  back to Cameron and Edmonds, 1999), and the case of two components of odd order in the graph of
  chords, one of which has a vertex whose two neighbours on `C` are not joined by a chord.
* `H2` is the rest: whenever the even vertices of a subgraph through `C` are pairwise
  non-consecutive, some chord joins two neighbours of even vertices.
-/

namespace OMA.R_mo_460794_R2

/-- The parity case: the even vertices are spread out on `C` and cannot be bypassed for free. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V) (C : G.Walk v₀ v₀), C.IsHamiltonianCycle →
    (∃ (G' : SimpleGraph V) (s x : V), G' ≤ G ∧ (∀ e ∈ C.edges, e ∈ G'.edgeSet) ∧
      s(s, x) ∈ C.edges ∧
      (∃ v, v ≠ s ∧ v ≠ x ∧ Odd (G'.neighborSet v).ncard) ∧
      (∀ u v, u ≠ s → u ≠ x → v ≠ s → v ≠ x → ¬ Odd (G'.neighborSet u).ncard →
        ¬ Odd (G'.neighborSet v).ncard → s(u, v) ∉ C.edges) ∧
      (∀ a b z z', G'.Adj a b → s(a, b) ∉ C.edges →
        z ≠ s → z ≠ x → z' ≠ s → z' ≠ x →
        ¬ Odd (G'.neighborSet z).ncard → ¬ Odd (G'.neighborSet z').ncard →
        s(a, z) ∈ C.edges → s(b, z') ∈ C.edges → False)) →
    ∃ v, ∃ D : G.Walk v v, D.IsCycle ∧
      Fintype.card V < (D.edges.map fun e => if e ∈ C.edges then 1 else 2).sum

/-- The remaining case: spread-out even vertices always have two neighbours joined by a chord. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V) (C : G.Walk v₀ v₀), C.IsHamiltonianCycle →
    (∀ v, ∃ w, G.Adj v w ∧ s(v, w) ∉ C.edges) →
    (∀ (G' : SimpleGraph V) (s x : V), G' ≤ G → (∀ e ∈ C.edges, e ∈ G'.edgeSet) →
      s(s, x) ∈ C.edges →
      (∃ v, v ≠ s ∧ v ≠ x ∧ Odd (G'.neighborSet v).ncard) →
      (∀ u v, u ≠ s → u ≠ x → v ≠ s → v ≠ x → ¬ Odd (G'.neighborSet u).ncard →
        ¬ Odd (G'.neighborSet v).ncard → s(u, v) ∉ C.edges) →
      ∃ a b z z', G'.Adj a b ∧ s(a, b) ∉ C.edges ∧
        z ≠ s ∧ z ≠ x ∧ z' ≠ s ∧ z' ≠ x ∧
        ¬ Odd (G'.neighborSet z).ncard ∧ ¬ Odd (G'.neighborSet z').ncard ∧
        s(a, z) ∈ C.edges ∧ s(b, z') ∈ C.edges) →
    ∃ v, ∃ D : G.Walk v v, D.IsCycle ∧
      Fintype.card V < (D.edges.map fun e => if e ∈ C.edges then 1 else 2).sum

theorem main : H1 → H2 → type_of% @OMA.S_mo_460794.main := by
  intro h1 h2 V _ _ G v₀ C hC hchord
  by_cases hQ : ∃ (G' : SimpleGraph V) (s x : V), G' ≤ G ∧ (∀ e ∈ C.edges, e ∈ G'.edgeSet) ∧
      s(s, x) ∈ C.edges ∧
      (∃ v, v ≠ s ∧ v ≠ x ∧ Odd (G'.neighborSet v).ncard) ∧
      (∀ u v, u ≠ s → u ≠ x → v ≠ s → v ≠ x → ¬ Odd (G'.neighborSet u).ncard →
        ¬ Odd (G'.neighborSet v).ncard → s(u, v) ∉ C.edges) ∧
      (∀ a b z z', G'.Adj a b → s(a, b) ∉ C.edges →
        z ≠ s → z ≠ x → z' ≠ s → z' ≠ x →
        ¬ Odd (G'.neighborSet z).ncard → ¬ Odd (G'.neighborSet z').ncard →
        s(a, z) ∈ C.edges → s(b, z') ∈ C.edges → False)
  · exact h1 V G v₀ C hC hQ
  · refine h2 V G v₀ C hC hchord ?_
    intro G' s x hle hsub hsx hodd hind
    by_contra hcon
    apply hQ
    refine ⟨G', s, x, hle, hsub, hsx, hodd, hind, ?_⟩
    intro a b z z' hab hnc hz1 hz2 hz3 hz4 hze hze' haz hbz
    exact hcon ⟨a, b, z, z', hab, hnc, hz1, hz2, hz3, hz4, hze, hze', haz, hbz⟩

end OMA.R_mo_460794_R2
