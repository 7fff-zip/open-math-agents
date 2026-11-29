import Mathlib

/-!
# OEIS A398738: no three collinear and no point in an earlier circumcircle

Source: https://oeis.org/A398738
Credit: Sudharsan Rajendiran

A398738 is the lexicographically earliest sequence of positive integers such that no three of the
points (n, a(n)) are collinear and no point (n, a(n)) lies inside or on the circle through any
three earlier points. Equivalently, a(1) = 1 and, for n >= 2, a(n) is the least k >= 1 such that
(n, k) lies on no line through two earlier points P(i) = (i, a(i)), i < n, and strictly outside the
circle through any three of them. With d2(n) = a(n) - 2 a(n-1) + a(n-2), the entry conjectures that
d2(n) /= 1 for infinitely many n. We state this conjecture (for n >= 3, where d2 is defined).

Conventions: the offset is 1; points are pairs of integers. Collinearity of p, q, r is the vanishing
of the orientation determinant `orient p q r`. For non-collinear p, q, r, the point d lies strictly
outside their circumcircle iff `orient p q r * incirc p q r d < 0`, where `incirc` is the standard
in-circle determinant. The sequence is built as a list `tab N` of its first N terms.
-/

namespace OMA.S_oeis_a398738

/-- Twice the signed area of the triangle p q r. -/
def orient (p q r : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- The in-circle determinant of p, q, r and d. -/
def incirc (p q r d : ℤ × ℤ) : ℤ :=
  Matrix.det !![p.1 - d.1, p.2 - d.2, (p.1 - d.1) ^ 2 + (p.2 - d.2) ^ 2;
    q.1 - d.1, q.2 - d.2, (q.1 - d.1) ^ 2 + (q.2 - d.2) ^ 2;
    r.1 - d.1, r.2 - d.2, (r.1 - d.1) ^ 2 + (r.2 - d.2) ^ 2]

/-- The point P(i+1) = (i+1, a(i+1)) from the list `l` of earlier terms. -/
def pt (l : List ℕ) (i : ℕ) : ℤ × ℤ := ((i + 1 : ℕ), (l.getD i 0 : ℤ))

/-- The point (n, k) is admissible after the terms `l` = [a(1), ..., a(n-1)]. -/
def Admissible (l : List ℕ) (k : ℕ) : Prop :=
  let d : ℤ × ℤ := ((l.length + 1 : ℕ), (k : ℤ))
  (∀ i j, i < j → j < l.length → orient (pt l i) (pt l j) d ≠ 0) ∧
    ∀ i j m, i < j → j < m → m < l.length →
      orient (pt l i) (pt l j) (pt l m) * incirc (pt l i) (pt l j) (pt l m) d < 0

/-- The first N terms of the sequence. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | N + 1 => tab N ++ [sInf {k : ℕ | 1 ≤ k ∧ Admissible (tab N) k}]

/-- A398738(n) for n >= 1. -/
noncomputable def a (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

/-- d2(n) = a(n) - 2 a(n-1) + a(n-2). -/
noncomputable def d2 (n : ℕ) : ℤ := (a n : ℤ) - 2 * a (n - 1) + a (n - 2)

theorem main : Set.Infinite {n : ℕ | 3 ≤ n ∧ d2 n ≠ 1} := by
  sorry

end OMA.S_oeis_a398738
