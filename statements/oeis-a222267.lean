import Mathlib

/-!
# A222267: Number of distinct lines defined by an n × n × n grid of points.

Source: https://oeis.org/A222267

The grid is the set of n^3 points with coordinates in [0, n-1]^3. `a(n)` is the
number of distinct lines through pairs of grid points. Following Schoenfield's
characterisation in the OEIS entry, each line is counted once, by the unique pair
(P, Q) of grid points on it with P of lower index j = x + n*y + n^2*z such that
the segment PQ contains no other grid point (the direction P -> Q is primitive)
and the line contains no other grid point beyond the P end (the point 2P - Q lies
outside the cube).

Conjecture (Tooth; exact constant by Weinberger, OEIS Nov 2026): a(n) ~ 7/(16*zeta(3)) * n^6,
where zeta(3) = 1.2020569... is Apéry's constant, so 7/(16*zeta(3)) = 0.3639594755...

The definition below was checked against the OEIS b-file: it reproduces
a(2)..a(7) = 28, 253, 1492, 5485, 17092, 41905 exactly. The ratios a(n)/n^6 at
n = 20, 50, 100, 150, 200 are 0.363868, 0.363985, 0.363950, 0.363959, 0.363958,
converging to 7/(16*zeta(3)) = 0.3639594755... (the older OEIS guess 0.3639537 is
4e-6 below the n = 100, 150, 200 ratios and is not the constant used here).

Offset note: the OEIS entry starts at n = 2; here a 0 = a 1 = 0 (no pairs).
-/

namespace OMA.S_oeis_a222267
open Filter Topology Finset

/-- A point of the n × n × n grid, as `(x, y, z)`. -/
abbrev Point := ℕ × ℕ × ℕ

/-- The index `j = x + n * y + n ^ 2 * z` of a grid point. -/
def idx (n : ℕ) (P : Point) : ℕ := P.1 + n * P.2.1 + n ^ 2 * P.2.2

/-- The grid of n^3 points with coordinates in `[0, n - 1]^3`. -/
def grid (n : ℕ) : Finset Point :=
  Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n)

/-- The direction from `P` to `Q`, as integers. -/
def dir (P Q : Point) : ℤ × ℤ × ℤ :=
  ((Q.1 : ℤ) - P.1, (Q.2.1 : ℤ) - P.2.1, (Q.2.2 : ℤ) - P.2.2)

/-- The segment `PQ` contains no other grid point: the coordinate differences of
`P` and `Q` are coprime. -/
def primitive (P Q : Point) : Prop :=
  Nat.gcd (Nat.gcd (dir P Q).1.natAbs (dir P Q).2.1.natAbs) (dir P Q).2.2.natAbs = 1

/-- The line through `P` and `Q` contains no other grid point beyond the `P` end:
the point `2P - Q` lies outside the cube. -/
def beyond (n : ℕ) (P Q : Point) : Prop :=
  2 * (P.1 : ℤ) - Q.1 < 0 ∨ 2 * (P.1 : ℤ) - Q.1 ≥ n ∨
    2 * (P.2.1 : ℤ) - Q.2.1 < 0 ∨ 2 * (P.2.1 : ℤ) - Q.2.1 ≥ n ∨
    2 * (P.2.2 : ℤ) - Q.2.2 < 0 ∨ 2 * (P.2.2 : ℤ) - Q.2.2 ≥ n

instance (n : ℕ) : DecidablePred
    (fun pq : Point × Point =>
      idx n pq.1 < idx n pq.2 ∧ primitive pq.1 pq.2 ∧ beyond n pq.1 pq.2) := by
  intro pq
  unfold primitive beyond
  infer_instance

/-- A222267(n): the number of distinct lines determined by the n × n × n grid,
counted via Schoenfield's unique representative pair for each line. -/
def a (n : ℕ) : ℕ :=
  ((grid n ×ˢ grid n).filter
    (fun pq => idx n pq.1 < idx n pq.2 ∧ primitive pq.1 pq.2 ∧ beyond n pq.1 pq.2)).card

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 6) Filter.atTop
      (𝓝 (7 / (16 * (riemannZeta 3).re))) := by
  sorry

end OMA.S_oeis_a222267
