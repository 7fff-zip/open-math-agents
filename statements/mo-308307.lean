import Mathlib

/-!
# Smooth lattice polygons whose edges contain no interior lattice points

Source: https://mathoverflow.net/questions/308307
Credit: Sudharsan Rajendiran

The question asks: for each integer `k ≥ 3`, is there a full-dimensional smooth lattice polygon with
`k` edges such that each edge contains only its two vertices as lattice points? (A lattice polygon
is smooth if at each vertex the primitive edge vectors from that vertex form a basis of `ℤ^2`.) The
question has no conjectured answer. A comment points to the classification of small smooth polygons
(no such 7-gon appears there) as evidence against it, and a small search finds no such pentagon or
heptagon with small coordinates. We state the negative answer: some `k ≥ 3` admits no such polygon.
(The more general question with prescribed edge lattice-point counts `a_i` is false already for
triangles, since a smooth triangle has all edges of equal lattice length; it is not stated here.)

Conventions: the polygon is given by its vertices `v : ZMod k → ℤ × ℤ` in counterclockwise cyclic
order, with edge vectors `e i = v (i + 1) - v i`. It is a convex polygon with exactly these `k`
vertices: `v` is injective, every vertex lies weakly to the left of every edge line, and consecutive
edges turn strictly left. An edge has no lattice points besides its endpoints iff its edge vector is
primitive (coordinates coprime); then the primitive edge vectors at vertex `v (i + 1)` are
`-e i` and `e (i + 1)`, so smoothness there says `det (e i, e (i + 1)) = 1` (which also gives the
strict left turn and full dimension).
-/

namespace OMA.S_mo_308307

/-- The determinant of two integer vectors in the plane. -/
def det2 (a b : ℤ × ℤ) : ℤ := a.1 * b.2 - a.2 * b.1

/-- The edge vector from vertex `i` to vertex `i + 1`. -/
def edge {k : ℕ} (v : ZMod k → ℤ × ℤ) (i : ZMod k) : ℤ × ℤ := v (i + 1) - v i

/-- `v` lists, counterclockwise, the vertices of a smooth convex lattice polygon with `k` edges,
each containing no lattice points other than its two endpoints. -/
def IsSmoothUnitEdgePolygon {k : ℕ} (v : ZMod k → ℤ × ℤ) : Prop :=
  Function.Injective v ∧
    (∀ i j : ZMod k, 0 ≤ det2 (edge v i) (v j - v i)) ∧
    (∀ i : ZMod k, Int.gcd (edge v i).1 (edge v i).2 = 1) ∧
    (∀ i : ZMod k, det2 (edge v i) (edge v (i + 1)) = 1)

theorem main :
    ¬ ∀ k : ℕ, 3 ≤ k → ∃ v : ZMod k → ℤ × ℤ, IsSmoothUnitEdgePolygon v := by
  sorry

end OMA.S_mo_308307
