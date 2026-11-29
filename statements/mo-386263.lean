import Mathlib

/-!
# Parity of oriented rooted spanning trees of a checkerboard planar graph

Source: https://mathoverflow.net/questions/386263 (CC BY-SA 4.0)

Question. Let a planar graph have vertices `v₀, …, vₙ` with `n` even, such that when the regions
of the complement are checkerboard-coloured, the black regions are `n` non-degenerate triangular
faces, each with clockwise orientation (every edge is oriented with its black face on its right;
parallel edges are allowed, as in the question's example). Prove that the number of oriented
rooted spanning trees, oriented from the root `v₀`, is odd. (An oriented spanning tree rooted at
`v` is an acyclic subgraph in which every vertex other than `v` has indegree `1`.)

`main` states the asker's claim.

Encoding (a combinatorial map, i.e. a hypermap in Walsh's bipartite form).
* The black triangles are indexed by `t : Fin n`; triangle `t` has vertices `tri t 0, tri t 1,
  tri t 2` listed in its orientation, and they are distinct (non-degenerate faces).
* Every edge of a checkerboard map separates a black face from a white one, so the edges are
  exactly the sides of the black triangles. The corner `(t, i)` of triangle `t` sits at vertex
  `tail tri (t, i) = tri t i`, and the side leaving that corner is the arc
  `tri t i → tri t (i+1)` (`head tri (t, i)`), oriented with its black face on one fixed side.
  Two black triangles can share a pair of vertices, which gives parallel edges.
* The embedding is the rotation `rot`: around each vertex it cyclically permutes the black corners
  at that vertex (one cycle per vertex), and the white faces are the cycles of
  `rot * next`, where `next (t, i) = (t, i+1)`. The last clause of `IsPlanarCheckerboard` says
  that `rot * next` has exactly `n + 1` cycles, via a labelling `w` whose fibres are exactly its
  cycles. With `n + 1` vertices, `n` black faces, `3n` corners and `n + 1` white faces, the
  hypermap Euler formula `V + E + F = N + 2 - 2g` gives genus `g = 0`; together with
  connectedness this is exactly a checkerboard map drawn in the plane (sphere). Mirroring the
  plane exchanges clockwise and anticlockwise, so the orientation convention is immaterial.
* A spanning subgraph is a set `S` of arcs (corners); it is an oriented spanning tree rooted at
  `v₀ = 0` when it has no directed cycle and every vertex other than `0` has indegree `1` in `S`.
-/

namespace OMA.S_mo_386263

/-- Successor of a corner inside its black triangle: `(t, i) ↦ (t, i + 1)`. -/
def next (n : ℕ) : Equiv.Perm (Fin n × Fin 3) :=
  Equiv.prodCongr (Equiv.refl (Fin n)) (finRotate 3)

/-- The vertex at corner `c`, i.e. the tail of the arc leaving that corner. -/
def tail {n : ℕ} (tri : Fin n → Fin 3 → Fin (n + 1)) (c : Fin n × Fin 3) : Fin (n + 1) :=
  tri c.1 c.2

/-- The head of the arc leaving corner `c`. -/
def head {n : ℕ} (tri : Fin n → Fin 3 → Fin (n + 1)) (c : Fin n × Fin 3) : Fin (n + 1) :=
  tri c.1 (c.2 + 1)

/-- `tri` and `rot` describe a connected checkerboard-coloured plane map on the vertices
`0, …, n` whose black faces are the `n` non-degenerate triangles `tri t`. -/
def IsPlanarCheckerboard (n : ℕ) (tri : Fin n → Fin 3 → Fin (n + 1))
    (rot : Equiv.Perm (Fin n × Fin 3)) : Prop :=
  (∀ t, Function.Injective (tri t)) ∧
  (∀ v, ∃ c, tail tri c = v) ∧
  (∀ c, tail tri (rot c) = tail tri c) ∧
  (∀ c d, tail tri c = tail tri d → ∃ k : ℕ, (rot ^ k) c = d) ∧
  (∀ v, Relation.ReflTransGen
    (fun a b => ∃ c, (tail tri c = a ∧ head tri c = b) ∨ (tail tri c = b ∧ head tri c = a)) 0 v) ∧
  (∃ w : Fin n × Fin 3 → Fin (n + 1), Function.Surjective w ∧
    (∀ c, w ((rot * next n) c) = w c) ∧
    ∀ c d, w c = w d → ∃ k : ℕ, ((rot * next n) ^ k) c = d)

/-- `S` (a set of arcs) is an oriented spanning tree rooted at `0`: it has no directed cycle and
every vertex other than `0` has indegree `1` in `S`. -/
def IsRootedTree {n : ℕ} (tri : Fin n → Fin 3 → Fin (n + 1)) (S : Finset (Fin n × Fin 3)) :
    Prop :=
  (¬ ∃ v, Relation.TransGen (fun a b => ∃ c ∈ S, tail tri c = a ∧ head tri c = b) v v) ∧
  ∀ v : Fin (n + 1), v ≠ 0 → (S.filter (fun c => head tri c = v)).card = 1

theorem main :
    ∀ n : ℕ, Even n → ∀ (tri : Fin n → Fin 3 → Fin (n + 1)) (rot : Equiv.Perm (Fin n × Fin 3)),
      IsPlanarCheckerboard n tri rot →
        Odd (Nat.card {S : Finset (Fin n × Fin 3) // IsRootedTree tri S}) := by
  sorry

end OMA.S_mo_386263
