import Mathlib

/-!
# OEIS A174531: coefficients of the Shevelev polynomials P_n

Source: https://oeis.org/A174531
Credit: Sudharsan Rajendiran

The polynomials are defined by P_1 = P_2 = 1 and, for n >= 2,
P_{n+1}(k) = (k+n) P_n(k) + (1/2)(2k+n+1) P_n(k+1) + (1/4)(4k+n) (n/2-1)! binomial(k+n/2-1, n/2-1)
if n is even, and
P_{n+1}(k) = ((k+n)/(4k+2n)) P_n(k) + (1/4) P_n(k+1)
  + ((4k+n)/(8k+4n)) ((n-1)/2)! binomial(k+(n-1)/2, (n-1)/2)
if n is odd. The sequence lists their coefficients from the leading one down to the constant term.
Conjectures (1) and (2) of the entry (integrality, and the value of P_n(0)) are now theorems. We
state the remaining conjectures (3) and (4) as a conjunction:
* (3) if n is even, then each coefficient of P_n does not exceed the corresponding coefficient of
  P_(n-1) (same power of k), with equality only for the last ones (the constant terms);
* (4) all coefficients of P_n, except the last one (the constant term), are multiples of n iff n is
  prime.

Conventions: P_n is a polynomial in ℚ[X]. For even m, (m/2-1)! binomial(k+m/2-1, m/2-1) is written
as the product of (k+i) for 1 <= i <= m/2-1, and similarly in the odd case. In the odd case the right
side is (1/(2(2k+n))) times a polynomial; the entry proves (Shevelev and Moses) that P_{n+1} is a
polynomial, so this division in ℚ[X] is exact. P_n has degree floor((n-1)/2), so in (3) the
corresponding coefficients are those of k^j with j <= (n-2)/2. In (4) a multiple of n is n z with z
an integer, and we take n >= 2 (for n = 1 the claim would fail vacuously, as P_1 = 1).
-/

namespace OMA.S_oeis_a174531

open Polynomial

/-- One step of the recursion: P_{n+1} from Q = P_n (n >= 2). -/
noncomputable def step (n : ℕ) (Q : ℚ[X]) : ℚ[X] :=
  if Even n then
    (X + C (n : ℚ)) * Q + C (1 / 2 : ℚ) * (2 * X + C ((n : ℚ) + 1)) * Q.comp (X + 1) +
      C (1 / 4 : ℚ) * (4 * X + C (n : ℚ)) * ∏ i ∈ Finset.Icc 1 (n / 2 - 1), (X + C (i : ℚ))
  else
    ((X + C (n : ℚ)) * Q + C (1 / 2 : ℚ) * (2 * X + C (n : ℚ)) * Q.comp (X + 1) +
      C (1 / 2 : ℚ) * (4 * X + C (n : ℚ)) * ∏ i ∈ Finset.Icc 1 ((n - 1) / 2), (X + C (i : ℚ))) /
      (C (2 : ℚ) * (2 * X + C (n : ℚ)))

/-- The polynomial P_n (P_0 is an unused placeholder). -/
noncomputable def P : ℕ → ℚ[X]
  | 0 => 1
  | n + 1 => if n ≤ 1 then 1 else step n (P n)

theorem main :
    (∀ n : ℕ, Even n → 2 ≤ n → ∀ j : ℕ, j ≤ (n - 2) / 2 →
      (P n).coeff j ≤ (P (n - 1)).coeff j ∧ ((P n).coeff j = (P (n - 1)).coeff j ↔ j = 0)) ∧
    (∀ n : ℕ, 2 ≤ n →
      ((∀ j : ℕ, 1 ≤ j → ∃ z : ℤ, (P n).coeff j = (n : ℚ) * z) ↔ n.Prime)) := by
  sorry

end OMA.S_oeis_a174531
