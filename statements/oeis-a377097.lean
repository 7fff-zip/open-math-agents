import Mathlib

/-!
# OEIS A377097

A377097: G.f. A(x) satisfies [x^(2*n)] A(x)^(5*n) = 5 and
[x^(2*n+1)] A(x)^(5*n+2) = [x^(2*n+1)] A(x)^(5*n+3) for n >= 1.

Source: https://oeis.org/A377097 (offset 0; data 1, 1, -1, -7, 74, -371, 579, 8500, ...)

Formula (3) in the entry (conjecture, Paul D. Hanna):
[x^(2*n+1)] A(x)^(5*n+2) = (5*n+3) * Product_{k=1..n} (5*k + 2) for n >= 1.

Formalization:
* `A` ranges over power series over `ℚ` with `A(0) = 1` and `[x^1] A = 1` (the listed terms
  `a(0) = a(1) = 1`). The two defining conditions then determine every further coefficient
  (each `n` fixes `a(2n)` and `a(2n+1)`), so the sequence's g.f. is the unique such series; the
  conditions alone leave `a(1)` free (for instance `A(-x)` satisfies them too), which is why
  `a(1) = 1` is part of the data here.
* `main` states that the g.f. of A377097 exists and satisfies formula (3): there is a series
  with these initial terms satisfying both defining conditions and formula (3).
* Note: the entry's own table of powers shows `[x^3] A(x)^7 = -56`, while (3) at `n = 1` gives
  `8 * 7 = 56`; the table's values match `(-1)^n` times the product, so the intended formula
  presumably carries the sign `(-1)^n`. The literal formula is the one stated here.
-/

namespace OMA.S_oeis_a377097

open PowerSeries

/-- Formula (3) of A377097, with the defining conditions of its g.f. -/
theorem main :
    ∃ A : PowerSeries ℚ, constantCoeff A = 1 ∧ coeff 1 A = 1 ∧
      (∀ n : ℕ, 1 ≤ n → coeff (2 * n) (A ^ (5 * n)) = 5) ∧
      (∀ n : ℕ, 1 ≤ n → coeff (2 * n + 1) (A ^ (5 * n + 2)) = coeff (2 * n + 1) (A ^ (5 * n + 3))) ∧
      (∀ n : ℕ, 1 ≤ n → coeff (2 * n + 1) (A ^ (5 * n + 2)) =
        ((5 * n + 3 : ℕ) : ℚ) * ∏ k ∈ Finset.Icc 1 n, ((5 * k + 2 : ℕ) : ℚ)) := by
  sorry

end OMA.S_oeis_a377097
