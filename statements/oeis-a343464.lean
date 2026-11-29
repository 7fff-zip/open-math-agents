import Mathlib.Analysis.Convex.Segment
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Real.Basic
import Mathlib.InformationTheory.Hamming

/-!
# A343464: Minimal obstructions to induced Hamming embeddings are planar

Source: https://oeis.org/A343464 (Don Knuth)
Hamming graph convention: https://oeis.org/A343463
Credit: @Alienchisel

In a Hamming graph, vertices are tuples and adjacency means differing in
exactly one coordinate. A minimal obstruction admits no induced embedding
into any Hamming graph, but deleting any one vertex permits such an embedding.

For finite simple graphs, planarity is expressed by a straight-line plane
drawing, using Fáry's theorem (https://acta.bibl.u-szeged.hu/13574/).
-/

namespace OMA.S_oeis_a343464

/-- An induced embedding into a finite Cartesian product of complete graphs. -/
def HammingEmbeddable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (d : ℕ) (size : Fin d → ℕ) (f : V ↪ ((i : Fin d) → Fin (size i))),
    ∀ u v : V, G.Adj u v ↔ hammingDist (f u) (f v) = 1

/-- Distinct vertices, with edge interiors disjoint from vertices and each other. -/
def HasPlaneDrawing {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ p : V ↪ (ℝ × ℝ),
    (∀ u v w : V, G.Adj u v → p w ∉ openSegment ℝ (p u) (p v)) ∧
    ∀ u v x y : V, G.Adj u v → G.Adj x y →
      ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) →
      Disjoint (openSegment ℝ (p u) (p v)) (openSegment ℝ (p x) (p y))

theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ¬ HammingEmbeddable G →
      (∀ v : Fin n, HammingEmbeddable (G.induce {w | w ≠ v})) →
      HasPlaneDrawing G := by
  sorry

end OMA.S_oeis_a343464
