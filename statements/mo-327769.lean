import Mathlib.Combinatorics.SimpleGraph.IncMatrix
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Incidence, adjacency and Laplacian matrices of a total graph

Source: https://mathoverflow.net/questions/327769.

The total graph has the disjoint union of vertices and edges as its vertices.
Its two diagonal adjacency blocks are the original and line graph, and its
mixed block is the unsigned incidence matrix.
-/

namespace OMA.S_mo_327769

open Matrix
open scoped Matrix

def totalAdj {V : Type} (G : SimpleGraph V) :
    (V ⊕ G.edgeSet) → (V ⊕ G.edgeSet) → Prop
  | .inl u, .inl v => G.Adj u v
  | .inl u, .inr e => u ∈ (e : Sym2 V)
  | .inr e, .inl v => v ∈ (e : Sym2 V)
  | .inr e, .inr f => G.lineGraph.Adj e f

def totalGraph {V : Type} (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj := totalAdj G
  symm.symm := by
    intro a b h
    cases a <;> cases b
    · exact G.symm.symm _ _ h
    · exact h
    · exact h
    · exact G.lineGraph.symm.symm _ _ h
  loopless.irrefl := by
    intro a
    cases a
    · exact G.loopless.irrefl _
    · exact G.lineGraph.loopless.irrefl _

noncomputable def incidence {V : Type} (G : SimpleGraph V) : Matrix V G.edgeSet ℝ := by
  classical
  exact fun v e => if v ∈ (e : Sym2 V) then 1 else 0

noncomputable def lineMatrix {V : Type} (G : SimpleGraph V) :
    Matrix G.edgeSet G.edgeSet ℝ := by
  classical
  exact G.lineGraph.adjMatrix ℝ

noncomputable def totalMatrix {V : Type} (G : SimpleGraph V) :
    Matrix (V ⊕ G.edgeSet) (V ⊕ G.edgeSet) ℝ := by
  classical
  exact (totalGraph G).adjMatrix ℝ

noncomputable def totalLaplacian {V : Type} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : Matrix (V ⊕ G.edgeSet) (V ⊕ G.edgeSet) ℝ := by
  classical
  exact (totalGraph G).lapMatrix ℝ

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] [Fintype G.edgeSet],
      incidence G * (incidence G)ᵀ = G.degMatrix ℝ + G.adjMatrix ℝ ∧
      (incidence G)ᵀ * incidence G = lineMatrix G + 2 • (1 : Matrix G.edgeSet G.edgeSet ℝ) ∧
      totalMatrix G = Matrix.fromBlocks (G.adjMatrix ℝ) (incidence G) (incidence G)ᵀ
        ((incidence G)ᵀ * incidence G - 2 • (1 : Matrix G.edgeSet G.edgeSet ℝ)) ∧
      (totalLaplacian G).rank = (G.lapMatrix ℝ).rank + Fintype.card G.edgeSet := by
  sorry

end OMA.S_mo_327769

