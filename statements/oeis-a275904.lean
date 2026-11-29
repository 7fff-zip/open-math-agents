import Mathlib

/-!
# A275904: order of the recurrence for the Pisot sequence T(n, n^2-n+1)

Source: https://oeis.org/A275904
Credit: @max-otc

Claim (David Boyd's conjecture): a(6) = 6852224, where a(n) is the degree of the denominator of the minimal rational generating function of the Pisot sequence T(n, n^2-n+1).
Conventions: T(a0,a1) has t(k+2) = nearest integer to t(k+1)^2 / t(k), computed in ℚ with `round`, and indexing from k = 0.
a(n) is the least degree of a nonzero polynomial Q over ℚ such that Q times the generating function is a polynomial. This equals the degree of the reduced denominator. The offset of a is 1.
Not stated here: the conjectured explicit generating function A(x)/(1+x - x*A(x)).
-/

namespace OMA.S_oeis_a275904

/-- One step of the Pisot recurrence on a pair of consecutive terms. -/
def step (p : ℤ × ℤ) : ℤ × ℤ := (p.2, round (((p.2 : ℚ) ^ 2) / (p.1 : ℚ)))

/-- The Pisot sequence T(a0,a1), indexed from 0. -/
def pisotT (a0 a1 : ℤ) (k : ℕ) : ℤ := (step^[k] (a0, a1)).1

/-- Degree of the denominator of the minimal generating function of T(n, n^2-n+1). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ Q P : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree = d ∧
    PowerSeries.mk (fun k => (pisotT (n : ℤ) ((n ^ 2 - n + 1 : ℕ) : ℤ) k : ℚ)) *
      (Q : PowerSeries ℚ) = (P : PowerSeries ℚ)}

theorem main : a 6 = 6852224 := by
  sorry

end OMA.S_oeis_a275904
