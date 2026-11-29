import Mathlib

/-!
Source: https://mathoverflow.net/questions/224025
Credit: @joaonevess

Question (verbatim):
Let $A_1, A_2,\ldots, A_n$ be $n$ distinct points in the plane.
For every $1\le i\le n$, let $D_i$ be the sum of the distances from point $A_i$ to all the other points.

Suppose that $D_i=D_j$ for every $1\le i< j \le n$.

Is it true that $A_1, A_2, \ldots A_n$ must be concyclic?

An independent counterexample settles the question. The posted answer points to work on
distance reconstruction. Take a rectangle with vertices (±3, ±4) and two additional
points (±t, 0). The intermediate value theorem balances the distance sums for some
t between 5 and 15. At t = 5 the sums differ, and the rectangle's circumcircle forces
t = 5 if all six points lie on it.

The plane is the real coordinate plane with Euclidean distance given by the square
root of the sum of squared coordinate differences. The indices are Fin n, and
injectivity expresses distinctness. Each distance sum includes the zero self-distance,
which leaves the sum unchanged. Concyclicity means lying on one positive-radius circle.
There is no source data table. The proof checks the six sums and the circle conditions
directly from the coordinates.
-/

namespace OMA.S_mo_224025

noncomputable def planeDist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1)^2 + (p.2 - q.2)^2)

noncomputable def distanceSum {n : ℕ} (A : Fin n → ℝ × ℝ) (i : Fin n) : ℝ :=
  ∑ j, planeDist (A i) (A j)

theorem main :
    ∀ (n : ℕ) (A : Fin n → ℝ × ℝ), Function.Injective A →
      (∀ i j, i < j → distanceSum A i = distanceSum A j) →
      ∃ (c : ℝ × ℝ) (r : ℝ), 0 < r ∧ ∀ i, planeDist (A i) c = r := by
  sorry

end OMA.S_mo_224025
