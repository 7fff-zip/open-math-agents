import FormalConjectures.ErdosProblems.«545»

-- Reduction Erdos545.erdos_545.R1 of Erdős Problem 545
-- Credit: @Oceanswave

/-!
# Handshaking & Canonical `Fin v` Reduction of Erdős Problem 545 (Erdős–Graham Ramsey Extremality)

Reduces Erdős Problem 545 (maximal diagonal Ramsey number `R(G)` among isolate-free graphs `G` with
`m = C(n, 2) + t` edges) into two exact, lossless components:
1. `H1`: **Handshaking Vertex Bound & Isomorphism Canonicalization** — every finite isolate-free
   graph `G` on an arbitrary `V : Type` with `m` edges has at most `2 * m` vertices and is
   isomorphic to an isolate-free `m`-edge graph `G'` on `Fin v` (`v ≤ 2 * m`) with identical
   diagonal Ramsey number `R(G) = R(G')`.
2. `H2`: **Canonical `Fin v` Ramsey Extremality Core** — the exact Erdős–Graham inequality
   restricted to canonical graphs on `Fin v` with `v ≤ 2 * m`.
-/

namespace OMA.R_Erdos545_erdos_545_R1

open Filter SimpleGraph
open scoped Classical

/-- Handshaking vertex bound and isomorphism canonicalization: any isolate-free graph `G` with `m`
edges on a finite type `V` is Ramsey-equivalent to an isolate-free `m`-edge graph `G'` on `Fin v`
with `v ≤ 2 * m`. -/
def H1 : Prop :=
  ∀ (m : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, 0 < G.degree v) →
    G.edgeSet.ncard = m →
    ∃ (v : ℕ) (G' : SimpleGraph (Fin v)),
      v ≤ 2 * m ∧
      (∀ x : Fin v, 0 < G'.degree x) ∧
      G'.edgeSet.ncard = m ∧
      SimpleGraph.diagonalGraphRamsey G = SimpleGraph.diagonalGraphRamsey G'

/-- Canonical `Fin v` Erdős–Graham Ramsey extremality core: for sufficiently large
`m = n.choose 2 + t` (`t < n`), every isolate-free `m`-edge graph on `Fin v` (`v ≤ 2 * m`)
satisfies `R(G) ≤ R(knPlusTEdges n t)`. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ (n t : ℕ), t < n → m = n.choose 2 + t →
    ∀ (v : ℕ), v ≤ 2 * m → ∀ (G : SimpleGraph (Fin v)),
      (∀ x : Fin v, 0 < G.degree x) →
      G.edgeSet.ncard = m →
      SimpleGraph.diagonalGraphRamsey G ≤
        SimpleGraph.diagonalGraphRamsey (Erdos545.knPlusTEdges n t)

theorem main : H1 → H2 → type_of% @Erdos545.erdos_545 := by
  intro h1 h2
  filter_upwards [h2] with m hm
  intro n t htn hm_eq V hfin G hdec hdeg hedge
  obtain ⟨v, G', hv, hdeg', hedge', hram⟩ := h1 m V G hdeg hedge
  rw [hram]
  exact hm n t htn hm_eq v hv G' hdeg' hedge'

end OMA.R_Erdos545_erdos_545_R1
