import Mathlib

/-!
Source: https://mathoverflow.net/questions/447896

A matching is encoded by the involution that swaps each edge's endpoints and
fixes unmatched vertices. The construction adds three ports per vertex.
Its adjacency matrix can be computed in quadratic time by querying the input
graph for pairs of original vertices and comparing indices elsewhere.
-/

open Finset Function

namespace OMA.S_mo_447896

/-- A matching records each vertex's partner, or the vertex itself if unmatched. -/
abbrev Matching {V : Type*} (G : SimpleGraph V) :=
  {m : V → V // Involutive m ∧ ∀ x, m x = x ∨ G.Adj x (m x)}

/-- A perfect matching has a partner at every vertex. -/
abbrev PerfectMatching {V : Type*} (G : SimpleGraph V) :=
  {m : V → V // Involutive m ∧ ∀ x, G.Adj x (m x)}

inductive Vertex (n : ℕ)
  | original : Fin n → Vertex n
  | port : Fin n → Fin 3 → Vertex n
  deriving DecidableEq, Fintype

/-- Attach one triangle to each vertex and link consecutive triangles into a path. -/
def Expand {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Vertex n) where
  Adj
    | .original i, .original j => G.Adj i j
    | .original i, .port j q => i = j ∧ q = 0
    | .port i p, .original j => i = j ∧ p = 0
    | .port i p, .port j q =>
        (i = j ∧ p ≠ q) ∨
        (j.val = i.val + 1 ∧ p = 2 ∧ q = 1) ∨
        (i.val = j.val + 1 ∧ p = 1 ∧ q = 2)
  symm := by
    constructor
    intro a b h
    cases a <;> cases b <;> dsimp at h ⊢
    · exact G.adj_symm h
    · aesop
    · aesop
    · aesop
  loopless := by constructor; intro a; cases a <;> simp

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    Fintype.card (Vertex n) = 4 * n ∧
      Nat.card (Matching G) = Nat.card (PerfectMatching (Expand G)) := by sorry

end OMA.S_mo_447896
