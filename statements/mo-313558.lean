import Mathlib

/-!
# MathOverflow 313558: distinguishing edge colourings of biconnected graphs

Source: https://mathoverflow.net/questions/313558
Credit: Sudharsan Rajendiran

A colouring of the edges of a graph is distinguishing if no non-identity automorphism of the graph
preserves it (the colouring need not be proper). Problem (Imrich, Kalinowski and Pilsniak, Lviv
Scottish Book, 2018): is it true that each biconnected graph has a distinguishing edge colouring with
`1 + ⌈Δ^{1/δ}⌉` colours, where `Δ` and `δ` are the largest and smallest vertex degrees? We state
that it is true.

Conventions: graphs are finite simple graphs `G : SimpleGraph V` on a `Fintype V`. Biconnected means
at least `3` vertices, connected, and connected after removing any single vertex (the graph `K₂`,
which has no distinguishing edge colouring at all, is excluded as usual). An edge colouring with `k`
colours is `c : Sym2 V → Fin k` (only its values on edges matter); an automorphism `φ` preserves `c`
if `c (e.map φ) = c e` for every edge `e`. `Δ = G.maxDegree`, `δ = G.minDegree`, and
`⌈Δ^{1/δ}⌉` is `Nat.ceil` of the real power.
-/

namespace OMA.S_mo_313558

/-- `G` is biconnected: at least three vertices, connected, and still connected after deleting
any one vertex. -/
def IsBiconnected {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧ ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected

/-- The edge colouring `c` is distinguishing: the only automorphism of `G` preserving the colour
of every edge is the identity. -/
def IsDistinguishing {V : Type} {k : ℕ} (G : SimpleGraph V) (c : Sym2 V → Fin k) : Prop :=
  ∀ φ : G ≃g G, (∀ e ∈ G.edgeSet, c (e.map φ) = c e) → φ = 1

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsBiconnected G →
        ∃ c : Sym2 V → Fin (1 + ⌈(G.maxDegree : ℝ) ^ ((1 : ℝ) / G.minDegree)⌉₊),
          IsDistinguishing G c := by
  sorry

end OMA.S_mo_313558
