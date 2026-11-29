import OMAStatements.S_mo_460794
import Mathlib

-- Reduction mo-460794.R3 of Do uniquely Hamiltonian graphs have cycles of a sufficiently long length?
-- Credit: @t1c1
-- Author: Thomas Ciszek

/-!
# Even vertices are optional, and a chord-free arc is forced

A cycle that uses `k` chords and misses `t` vertices has weight `n - t + k`.

Let `G'` be a spanning subgraph that contains the Hamiltonian cycle `C`, and let `s x` be an edge
of `C`. By the parity theorem of Cameron and Thomassen (J. Combin. Theory Ser. B 143 (2020)),
besides `C` there is a second cycle of `G'` through `s x` that contains every vertex of odd degree.

Run along `C` from `s` through `x` and stop at the first vertex that has a chord of `G'`; call
the vertices passed `s, x, L`. A vertex without a chord of `G'` has only its two neighbours on `C`,
so the second cycle, which enters it, must leave it along `C`. Hence it contains the whole arc
`s, x, L`, and only even vertices off that arc can be missed. If no two of those are consecutive
on `C`, and no chord of `G'` joins two of their neighbours on `C`, each missed vertex forces two
distinct chords and the second cycle is heavier than `C`.

* `H1` is this case. With `L` empty it is reduction R2. The arc lets `G'` keep chords only where
  they are needed: by exhaustive search, every graph of order at most 14 in which each vertex lies
  on a chord has such a `G'`, including the seven covers of order 14 that R2 does not reach.
* `H2` is the rest: whenever the even vertices off such an arc are pairwise non-consecutive, some
  chord joins two neighbours of them.
-/

namespace OMA.R_mo_460794_R3

/-- The parity case with a forced arc `s, x, L` along `C`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V) (C : G.Walk v₀ v₀), C.IsHamiltonianCycle →
    (∃ (G' : SimpleGraph V) (s x : V) (L : List V), G' ≤ G ∧ (∀ e ∈ C.edges, e ∈ G'.edgeSet) ∧
      s(s, x) ∈ C.edges ∧ (s :: x :: L).Nodup ∧
      (x :: L).IsChain (fun a b => s(a, b) ∈ C.edges) ∧
      (∀ a ∈ (x :: L).dropLast, ∀ w, G'.Adj a w → s(a, w) ∈ C.edges) ∧
      (∃ v, v ≠ s ∧ v ≠ x ∧ Odd (G'.neighborSet v).ncard) ∧
      (∀ u v, u ∉ s :: x :: L → v ∉ s :: x :: L → ¬ Odd (G'.neighborSet u).ncard →
        ¬ Odd (G'.neighborSet v).ncard → s(u, v) ∉ C.edges) ∧
      (∀ a b z z', G'.Adj a b → s(a, b) ∉ C.edges →
        z ∉ s :: x :: L → z' ∉ s :: x :: L →
        ¬ Odd (G'.neighborSet z).ncard → ¬ Odd (G'.neighborSet z').ncard →
        s(a, z) ∈ C.edges → s(b, z') ∈ C.edges → False)) →
    ∃ v, ∃ D : G.Walk v v, D.IsCycle ∧
      Fintype.card V < (D.edges.map fun e => if e ∈ C.edges then 1 else 2).sum

/-- The remaining case: spread-out even vertices off every forced arc have two neighbours joined
by a chord. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v₀ : V) (C : G.Walk v₀ v₀), C.IsHamiltonianCycle →
    (∀ v, ∃ w, G.Adj v w ∧ s(v, w) ∉ C.edges) →
    (∀ (G' : SimpleGraph V) (s x : V) (L : List V), G' ≤ G → (∀ e ∈ C.edges, e ∈ G'.edgeSet) →
      s(s, x) ∈ C.edges → (s :: x :: L).Nodup →
      (x :: L).IsChain (fun a b => s(a, b) ∈ C.edges) →
      (∀ a ∈ (x :: L).dropLast, ∀ w, G'.Adj a w → s(a, w) ∈ C.edges) →
      (∃ v, v ≠ s ∧ v ≠ x ∧ Odd (G'.neighborSet v).ncard) →
      (∀ u v, u ∉ s :: x :: L → v ∉ s :: x :: L → ¬ Odd (G'.neighborSet u).ncard →
        ¬ Odd (G'.neighborSet v).ncard → s(u, v) ∉ C.edges) →
      ∃ a b z z', G'.Adj a b ∧ s(a, b) ∉ C.edges ∧
        z ∉ s :: x :: L ∧ z' ∉ s :: x :: L ∧
        ¬ Odd (G'.neighborSet z).ncard ∧ ¬ Odd (G'.neighborSet z').ncard ∧
        s(a, z) ∈ C.edges ∧ s(b, z') ∈ C.edges) →
    ∃ v, ∃ D : G.Walk v v, D.IsCycle ∧
      Fintype.card V < (D.edges.map fun e => if e ∈ C.edges then 1 else 2).sum

theorem main : H1 → H2 → type_of% @OMA.S_mo_460794.main := by
  intro h1 h2 V _ _ G v₀ C hC hchord
  by_cases hQ : ∃ (G' : SimpleGraph V) (s x : V) (L : List V), G' ≤ G ∧
      (∀ e ∈ C.edges, e ∈ G'.edgeSet) ∧
      s(s, x) ∈ C.edges ∧ (s :: x :: L).Nodup ∧
      (x :: L).IsChain (fun a b => s(a, b) ∈ C.edges) ∧
      (∀ a ∈ (x :: L).dropLast, ∀ w, G'.Adj a w → s(a, w) ∈ C.edges) ∧
      (∃ v, v ≠ s ∧ v ≠ x ∧ Odd (G'.neighborSet v).ncard) ∧
      (∀ u v, u ∉ s :: x :: L → v ∉ s :: x :: L → ¬ Odd (G'.neighborSet u).ncard →
        ¬ Odd (G'.neighborSet v).ncard → s(u, v) ∉ C.edges) ∧
      (∀ a b z z', G'.Adj a b → s(a, b) ∉ C.edges →
        z ∉ s :: x :: L → z' ∉ s :: x :: L →
        ¬ Odd (G'.neighborSet z).ncard → ¬ Odd (G'.neighborSet z').ncard →
        s(a, z) ∈ C.edges → s(b, z') ∈ C.edges → False)
  · exact h1 V G v₀ C hC hQ
  · refine h2 V G v₀ C hC hchord ?_
    intro G' s x L hle hsub hsx hnd hch hfree hodd hind
    by_contra hcon
    apply hQ
    refine ⟨G', s, x, L, hle, hsub, hsx, hnd, hch, hfree, hodd, hind, ?_⟩
    intro a b z z' hab hnc hz1 hz2 hze hze' haz hbz
    exact hcon ⟨a, b, z, z', hab, hnc, hz1, hz2, hze, hze', haz, hbz⟩

end OMA.R_mo_460794_R3
