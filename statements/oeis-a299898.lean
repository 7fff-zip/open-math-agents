import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Finset.Union

/-!
# OEIS A299898: coordination sequence of the ftu net

Source: https://oeis.org/A299898
Graph: the ftu Systre key in the RCSR archive distributed with Gavrog, revision
15f3cad6c8150847fa9347397235a24f728274a9, src/org/gavrog/apps/systre/rcsr.arc.
The undirected edge table uses the archive's quotient vertex numbering.
A vertex of the infinite graph is a quotient vertex with an integer translation.
The first node type is represented by quotient vertex 3 in translation zero.
The ball at radius n contains the vertices reachable by at most n edges.
This states the rational generating function and modular formula conjectured by
Hoang Xuan Thanh on July 1, 2026, and the earlier gfun recurrence, with offset 0. The numerator and denominator
of the source generating function both have their signs reversed so the
denominator has constant coefficient 1.
-/

namespace OMA.S_oeis_a299898

abbrev Vertex := ℕ × ℤ × ℤ × ℤ

/-- An edge (u,v,x,y,z) runs from u to the translate of v by (x,y,z). -/
abbrev Edge := ℕ × ℕ × ℤ × ℤ × ℤ

def edges : List Edge := [
  (1, 2, 0, 0, 0), (1, 3, 0, 0, 0), (1, 4, 0, 0, 0), (1, 5, 0, 0, 0),
  (2, 6, 0, 0, 0), (2, 7, 0, 0, 0), (2, 8, 0, 0, 0), (3, 6, 0, 0, 0),
  (3, 9, 0, 0, 0), (3, 10, 0, 0, 0), (4, 7, 0, 0, 0), (4, 11, 0, 0, 0),
  (4, 12, 0, 0, 0), (5, 8, 0, 0, 0), (5, 10, 0, 0, 0), (5, 12, 0, 0, 0),
  (6, 13, 0, 0, 0), (6, 14, 0, 0, 0), (7, 15, 0, 0, 0), (7, 16, 0, 0, 0),
  (8, 14, 0, 0, 0), (8, 16, 0, 0, 0), (9, 17, 0, 0, 0), (9, 18, 0, 0, 0),
  (9, 19, 0, 0, 0), (10, 14, 0, 0, 0), (10, 20, 0, 0, 0), (11, 21, 0, 0, 0),
  (11, 22, 0, 0, 0), (11, 23, 0, 0, 0), (12, 16, 0, 0, 0), (12, 24, 0, 0, 0),
  (13, 25, 0, 0, 0), (13, 26, 0, 0, 0), (13, 27, 0, 0, 0), (14, 28, 0, 0, 0),
  (15, 29, 0, 0, 0), (15, 30, 0, 0, 0), (15, 31, 0, 0, 0), (16, 32, 0, 0, 0),
  (17, 27, 0, 0, 0), (17, 33, 0, 0, 0), (17, 34, 0, 0, 0), (18, 33, 0, 0, 0),
  (18, 35, 0, 0, 0), (18, 36, 0, 0, 0), (19, 34, 0, 0, 0), (19, 36, 0, 0, 0),
  (19, 37, 0, 0, 0), (20, 38, 0, 0, 0), (20, 39, 0, 0, 0), (20, 40, 0, 0, 0),
  (21, 31, 0, 0, 0), (21, 41, 0, 0, 0), (21, 42, 0, 0, 0), (22, 41, 0, 0, 0),
  (22, 43, 0, 0, 0), (22, 44, 0, 0, 0), (23, 42, 0, 0, 0), (23, 44, 0, 0, 0),
  (23, 45, 0, 0, 0), (24, 46, 0, 0, 0), (24, 47, 0, 0, 0), (24, 48, 0, 0, 0),
  (25, 49, 0, 0, 0), (25, 50, 0, 0, 0), (25, 51, 0, 0, 0), (26, 50, 0, 0, 0),
  (26, 52, 0, 0, 0), (26, 53, 0, 0, 0), (27, 51, 0, 0, 0), (27, 53, 0, 0, 0),
  (28, 54, 0, 0, 0), (28, 55, 0, 0, 0), (28, 56, 0, 0, 0), (29, 57, 0, 0, 0),
  (29, 58, 0, 0, 0), (29, 59, 0, 0, 0), (30, 58, 0, 0, 0), (30, 60, 0, 0, 0),
  (30, 61, 0, 0, 0), (31, 59, 0, 0, 0), (31, 61, 0, 0, 0), (32, 62, 0, 0, 0),
  (32, 63, 0, 0, 0), (32, 64, 0, 0, 0), (33, 62, 1, 0, 0), (33, 63, 1, 0, 0),
  (34, 42, 0, 1, 0), (34, 63, 1, 0, 0), (35, 43, 0, 0, 0), (35, 62, 1, 0, 0),
  (35, 64, 1, 0, 0), (36, 63, 1, 0, 0), (36, 64, 1, 0, 0), (37, 45, 0, 1, 0),
  (37, 65, 0, 0, 0), (37, 66, 0, 0, 0), (38, 56, 0, 0, 0), (38, 57, 0, 0, 1),
  (38, 58, 0, 0, 1), (39, 57, 0, 0, 1), (39, 59, 0, 0, 1), (39, 65, 0, 0, 0),
  (40, 58, 0, 0, 1), (40, 59, 0, 0, 1), (40, 61, 0, 0, 1), (41, 54, 1, -1, 0),
  (41, 55, 1, -1, 0), (42, 55, 1, -1, 0), (43, 54, 1, -1, 0), (43, 56, 1, -1, 0),
  (44, 55, 1, -1, 0), (44, 56, 1, -1, 0), (45, 67, 0, 0, 0), (45, 68, 0, 0, 0),
  (46, 49, 0, -1, 1), (46, 50, 0, -1, 1), (46, 64, 0, 0, 0), (47, 49, 0, -1, 1),
  (47, 51, 0, -1, 1), (47, 67, 0, 0, 0), (48, 50, 0, -1, 1), (48, 51, 0, -1, 1),
  (48, 53, 0, -1, 1), (49, 57, 0, 0, 0), (52, 60, 0, 1, 0), (52, 66, -1, 1, -1),
  (52, 69, 0, 0, 0), (53, 61, 0, 1, 0), (54, 69, 0, 0, 0), (60, 68, -1, 1, -1),
  (60, 70, 0, 0, 0), (62, 70, 0, 0, 0), (65, 67, 0, 1, 0), (65, 71, 0, 0, 0),
  (66, 68, 0, 1, 0), (66, 71, 0, 0, 0), (67, 72, 0, 0, 0), (68, 72, 0, 0, 0),
  (69, 70, 0, 1, 0), (69, 71, -1, 1, -1), (70, 72, -1, 1, -1), (71, 72, 0, 1, 0)
]

def neighbors (p : Vertex) : Finset Vertex :=
  (edges.flatMap fun (u, v, dx, dy, dz) =>
    (if p.1 = u then [(v, p.2.1 + dx, p.2.2.1 + dy, p.2.2.2 + dz)] else []) ++
    (if p.1 = v then [(u, p.2.1 - dx, p.2.2.1 - dy, p.2.2.2 - dz)] else [])).toFinset

def ball : ℕ → Finset Vertex
  | 0 => {(3, 0, 0, 0)}
  | n + 1 => ball n ∪ (ball n).biUnion neighbors

def a : ℕ → ℕ
  | 0 => (ball 0).card
  | n + 1 => ((ball (n + 1)) \ ball n).card

def remQ (n modulus : ℕ) : ℚ := (n % modulus : ℕ)

def closedForm (n : ℕ) : ℚ :=
  let r7 := remQ (3*n^2+3*n+1) 7 + remQ n 7 + remQ (n+1) 7
    - remQ (n+2) 7 - remQ (n+4) 7
  let r8 := 4 * remQ (n+5) 8 + 3 * remQ (n+4) 8
    - 4 * remQ (n+7) 8 - 3 * remQ n 8
  let r9 := remQ (7*n+4) 9 + 2 * remQ n 9 + remQ (n+1) 9
    + remQ (n+2) 9 - remQ (n+3) 9 - 2 * remQ (n+4) 9
    - 2 * remQ (n+5) 9 + remQ (n+8) 9
  (11/7 : ℚ) * (n : ℚ)^2 - (13/63 : ℚ) * n + 31/42 + r7/7
    + remQ (n^2+n+2) 4 + r8/8 + r9/9 - (if n = 0 then 1 else 0)

abbrev Series := PowerSeries ℚ

noncomputable def generatingFunction : Series :=
  PowerSeries.mk fun n => (a n : ℚ)

noncomputable def numerator : Series :=
  let x : Series := PowerSeries.X
  1 + 3*x + 5*x^2 + 7*x^3 + 11*x^4 + 17*x^5 + 22*x^6 + 27*x^7 +
    32*x^8 + 35*x^9 + 36*x^10 + 36*x^11 + 35*x^12 + 32*x^13 +
    27*x^14 + 22*x^15 + 18*x^16 + 13*x^17 + 8*x^18 + 5*x^19 + 3*x^20 + x^21

noncomputable def denominator : Series :=
  let x : Series := PowerSeries.X
  (1-x)^3 * (1+x+x^2) * (1+x^4) * (1+x^3+x^6) *
    (1+x+x^2+x^3+x^4+x^5+x^6)

/-- The coefficients of n³, n², and n for each forward shift in the gfun recurrence. -/
def recurrenceCoefficients : List (ℤ × ℤ × ℤ) := [
  (-198, -3934, -22755), (-198, -4330, -26491), (-198, -4726, -30227),
  (-198, -5122, -33963), (-396, -9452, -60454), (-396, -10244, -67926),
  (-396, -11036, -75398), (-198, -7894, -60115), (-198, -8290, -63851),
  (0, -4752, -44832), (0, -4752, -44832), (198, -818, -22077),
  (198, -422, -18341), (396, 3908, 8150), (396, 4700, 15622),
  (396, 5492, 23094), (198, 2350, 7811), (198, 2746, 11547),
  (198, 3142, 15283), (198, 3538, 19019)
]

def recurrenceSum (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range recurrenceCoefficients.length,
    let (c3, c2, c1) := recurrenceCoefficients[k]?.getD (0, 0, 0)
    (c3 * (n : ℤ)^3 + c2 * (n : ℤ)^2 + c1 * n) * (a (n+k) : ℤ)

theorem main :
    denominator * generatingFunction = numerator ∧
    (∀ n, (a n : ℚ) = closedForm n) ∧ (∀ n, recurrenceSum n = 0) := by
  sorry

end OMA.S_oeis_a299898
