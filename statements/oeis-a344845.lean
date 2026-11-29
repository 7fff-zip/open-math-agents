import Mathlib

/-!
# A344845: a(n)/2 is the smallest possible area of a non-obtuse triangle with integer coordinates in the plane and with shortest side of length sqrt(A001481(n+1)).

Source: https://oeis.org/A344845
Credit: @joaonevess

Claim (FORMULA section, with m := A001481(n+1)): «a(n) > sqrt(3/4)*m (conjectured).»

Reading: offset 1. A001481 lists the numbers that are sums of two squares, 0, 1, 2, 4, 5, 8, ...
(offset 1), so A001481(n+1) is `m n = Nat.nth IsSumTwoSq n` (0-indexed `Nat.nth`, with `nth 0 = 0`).
A lattice triangle is three points `A B C` of ℤ²; it is non-obtuse when each of its three angles is
at most 90°, i.e. the dot product of the two edge vectors at each vertex is ≥ 0 (this also rules
out degenerate triangles with a positive shortest side, whose flat angle would be 180°). Its
shortest side has length sqrt(m) iff the least of the three squared side lengths equals m. Twice
the area is the absolute value of the cross product of `B - A` and `C - A`, so `a n` is the least
value of `twiceArea A B C` over such triangles (`sInf`). The claim is stated for every n ≥ 1. The
other conjecture of the entry (that 1/x(n) is always an integer, for the auxiliary density x(n))
is not part of this statement.

Data check: the sums of two squares below 70 come out as 0,1,2,4,5,8,9,10,13,16,17,18,20,25,...
(A001481), and a bounded search (A = origin, B and C in [-12,12]²) of the same minimum gives, for
the 29 values m = 1,...,64, the DATA line 1,2,4,5,8,9,10,12,16,15,18,20,23,24,28,32,30,36,34,38,
39,42,49,45,48,52,55,58,56 in 28 of 29 places. The exception is a(27) (m = 58): the search finds
twice-area 53, not 55, from the acute triangle (0,0), (7,3), (6,-5) with squared sides 58, 65, 61
and twice-area |7*(-5) - 3*6| = 53; this triangle also satisfies every restriction of the entry's
own search formula (B = (7,3) with 7 ≥ 3 ≥ 0, |AC|² = 61 < 5m/4, |BC|² = 65 < 2m), so the DATA
term 55 appears to be a misprint for 53. The conjecture is stated for the defined minimum.
-/

namespace OMA.S_oeis_a344845

/-- Squared Euclidean distance between two lattice points. -/
def sqd (P Q : ℤ × ℤ) : ℤ := (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2

/-- Dot product of the edge vectors `B - A` and `C - A` at the vertex `A`. -/
def dotAt (A B C : ℤ × ℤ) : ℤ := (B.1 - A.1) * (C.1 - A.1) + (B.2 - A.2) * (C.2 - A.2)

/-- The triangle `ABC` has no obtuse angle (all three angles are at most 90°). -/
def NonObtuse (A B C : ℤ × ℤ) : Prop := 0 ≤ dotAt A B C ∧ 0 ≤ dotAt B C A ∧ 0 ≤ dotAt C A B

/-- Twice the area of the triangle `ABC`. -/
def twiceArea (A B C : ℤ × ℤ) : ℕ :=
  ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)).natAbs

/-- The squared length of the shortest side of `ABC`. -/
def shortest (A B C : ℤ × ℤ) : ℤ := min (min (sqd A B) (sqd B C)) (sqd C A)

/-- `k` is a sum of two squares (the defining property of A001481). -/
def IsSumTwoSq (k : ℕ) : Prop := ∃ x y : ℕ, x ^ 2 + y ^ 2 = k

/-- `m n = A001481(n+1)`: the `n`-th sum of two squares, counting `0` as the 0-th. -/
noncomputable def m (n : ℕ) : ℕ := Nat.nth IsSumTwoSq n

/-- A344845: twice the least area of a non-obtuse lattice triangle with shortest side `sqrt (m n)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {t : ℕ | ∃ A B C : ℤ × ℤ, NonObtuse A B C ∧ shortest A B C = (m n : ℤ) ∧
    t = twiceArea A B C}

theorem main : ∀ n : ℕ, 1 ≤ n → Real.sqrt (3 / 4) * (m n : ℝ) < (a n : ℝ) := by
  sorry

end OMA.S_oeis_a344845
