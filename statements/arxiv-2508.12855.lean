import Mathlib

/-!
# Spectral versus edge extremal non-r-partite H-free graphs

Source: https://arxiv.org/abs/2508.12855
Credit: Sudharsan Rajendiran

Conjecture 1.1 of Non-bipartite graphs without theta subgraphs (arXiv:2508.12855): let `H` be an
arbitrary color-critical graph with `χ(H) = r + 1 ≥ 3`. For sufficiently large `n`,
`SPEX_{r+1}(n, H) ⊆ EX_{r+1}(n, H)`, where `EX_{r+1}(n, H)` (resp. `SPEX_{r+1}(n, H)`) is the family of
`n`-vertex `H`-free non-`r`-partite graphs with the maximum size (resp. maximum spectral radius).

Conventions: graphs are simple graphs on `Fin n`; `H` is a simple graph on `Fin k`. `H` is
color-critical if deleting some edge lowers its chromatic number. `H`-free means `H` is not a subgraph
of `G` (`H.Free G`); non-`r`-partite means not `r`-colorable. The size is the number of edges and the
spectral radius is the largest real eigenvalue of the adjacency matrix, `sSup (spectrum ℝ A(G))`.
-/

namespace OMA.S_arxiv_2508_12855

/-- `H` is color-critical: some edge `e` of `H` has `χ(H - e) < χ(H)`. -/
def ColorCritical {k : ℕ} (H : SimpleGraph (Fin k)) : Prop :=
  ∃ x y : Fin k, H.Adj x y ∧ (H.deleteEdges {s(x, y)}).chromaticNumber < H.chromaticNumber

/-- `G` is an `H`-free non-`r`-partite graph on `n` vertices. -/
def Admissible {k n : ℕ} (H : SimpleGraph (Fin k)) (r : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  H.Free G ∧ ¬ G.Colorable r

open Classical in
/-- The spectral radius of `G`: the largest eigenvalue of its adjacency matrix. -/
noncomputable def specRad {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sSup (spectrum ℝ (G.adjMatrix ℝ))

/-- `G ∈ EX_{r+1}(n, H)`: admissible with the maximum number of edges. -/
def InEX {k n : ℕ} (H : SimpleGraph (Fin k)) (r : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  Admissible H r G ∧
    ∀ G' : SimpleGraph (Fin n), Admissible H r G' → Nat.card G'.edgeSet ≤ Nat.card G.edgeSet

/-- `G ∈ SPEX_{r+1}(n, H)`: admissible with the maximum spectral radius. -/
def InSPEX {k n : ℕ} (H : SimpleGraph (Fin k)) (r : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  Admissible H r G ∧ ∀ G' : SimpleGraph (Fin n), Admissible H r G' → specRad G' ≤ specRad G

theorem main :
    ∀ (k r : ℕ) (H : SimpleGraph (Fin k)), 2 ≤ r → H.chromaticNumber = (r + 1 : ℕ) →
      ColorCritical H →
      ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), InSPEX H r G → InEX H r G := by
  sorry

end OMA.S_arxiv_2508_12855
