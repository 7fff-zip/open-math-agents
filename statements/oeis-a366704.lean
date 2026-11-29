import Mathlib

/-!
# Sphinx tilings of a triangular frame

Source: https://oeis.org/A366704
Credit: @darylmartis

Use lattice axes at 60 degrees. A unit triangle is specified by three times
its centroid. The two triangles in a unit lattice parallelogram have offsets
`(1, 1)` and `(2, 2)` from three times its lower lattice vertex.
-/

namespace OMA.S_oeis_a366704

abbrev Point := ℤ × ℤ

/-- The unit triangles inside the triangle with lattice vertices (0,0), (n,0), (0,n). -/
def triangle (n : ℕ) : Finset Point :=
  let axis := Finset.range (3 * n)
  let cells := (axis.product axis).filter fun p =>
    p.1 % 3 = p.2 % 3 ∧ p.1 % 3 ≠ 0 ∧ p.1 + p.2 < 3 * n
  cells.image fun p => ((p.1 : ℤ), (p.2 : ℤ))

/-- Translating the inner triangle by (4,4) in lattice units aligns the two centroids. -/
def frame (n : ℕ) : Finset Point :=
  triangle (n + 12) \ (triangle n).image (fun p => p + (12, 12))

/-- Five consecutive unit triangles along the base, and one above the left end. -/
def sphinx : Finset Point :=
  {(1, 1), (2, 2), (4, 1), (5, 2), (7, 1), (1, 4)}

def turn (p : Point) : Point := (-p.2, p.1 + p.2)

/-- Six rotations through multiples of 60 degrees and the optional reflection in x = y. -/
def orient (g : Fin 6 × Bool) (p : Point) : Point :=
  (turn^[g.1.val]) (if g.2 then (p.2, p.1) else p)

/-- Anchor the image of the first cell at `a`. Lattice translations in these
coordinates have both components divisible by three. -/
def copiesAt (a : Point) : Finset (Finset Point) :=
  let dirs := (Finset.univ : Finset (Fin 6 × Bool)).filter fun g =>
    let b := orient g (1, 1)
    (a.1 - b.1) % 3 = 0 ∧ (a.2 - b.2) % 3 = 0
  dirs.image fun g =>
    sphinx.image fun p => a + (orient g p - orient g (1, 1))

/-- Count unordered exact covers of the fixed frame. A tile is its set of cells. -/
def a (n : ℕ) : ℕ :=
  let board := frame n
  let tiles := (board.biUnion copiesAt).filter fun t => t ⊆ board
  (tiles.powerset.filter fun s =>
    s.biUnion id = board ∧ ∀ t ∈ s, ∀ u ∈ s, t ≠ u → Disjoint t u).card

theorem main :
    (∀ k : ℕ, a (3 * k + 2) = 144) ∧
    (∀ k : ℕ, a (3 * k + 1) = 180 * k + 216) := by
  sorry

end OMA.S_oeis_a366704
