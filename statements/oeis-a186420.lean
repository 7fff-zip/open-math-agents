import Mathlib

/-!
# A186420: a(n) = binomial(2n,n)^4

Source: https://oeis.org/A186420
Credit: @trnorga

The entry (comment by Peter Bala, Oct 27 2025) introduces

  E(x) = exp( (1/16) * Sum_{n >= 1} a(n) * x^n / n )
       = 1 + x + 41*x^2 + 3374*x^3 + 379330*x^4 + 50922125*x^5 + 7664550332*x^6 + ...

and records that E(x) `appears to have integer coefficients`. That observation is the conjecture
stated here: every coefficient of E(x) is an integer.

Formal reading: writing E(x) = Sum_m e(m) x^m and differentiating
E'(x) = E(x) * (1/16) * Sum_{n >= 1} a(n) x^(n-1) gives, for m >= 0,

  (m+1) * e(m+1) = (1/16) * Sum_{k=1}^{m+1} a(k) * e(m+1-k),   e(0) = 1,

which is the recursion used for `e` below (the sum over `Fin m` is the sum over k = 1..m, written
with j = k - 1 : Fin m). The conjecture is that e(m) is an integer for every m.

Remarks: the recursion reproduces the coefficients displayed in the entry, 1, 1, 41, 3374,
379330, 50922125, 7664550332, and all 46 coefficients e(0), ..., e(45) computed with exact
rational arithmetic are integers. The further conjectures in the same comment (supercongruences
for the sequences [x^n] F(x)^(k n) and [x^n] E(x)^(k n)) are separate claims and are not stated
here.
-/

namespace OMA.S_oeis_a186420

/-- A186420: a(n) = binomial(2n,n)^4. -/
def a (n : ℕ) : ℕ := (Nat.choose (2 * n) n) ^ 4

/-- Coefficients e(m) of E(x) = exp((1/16) * Sum_{n >= 1} a(n) x^n / n), defined by the
recursion (m+1) * e(m+1) = (1/16) * Sum_{k=1}^{m+1} a(k) * e(m+1-k) with e(0) = 1. -/
noncomputable def e (n : ℕ) : ℚ :=
  Nat.strongRecOn n fun m ih =>
    if hm : m = 0 then 1
    else
      (∑ j : Fin m, (a (j.1 + 1) : ℚ) * ih (m - (j.1 + 1)) (by have := j.2; omega)) /
        (16 * (m : ℚ))

theorem main : ∀ n : ℕ, ∃ m : ℤ, e n = (m : ℚ) := by
  sorry

end OMA.S_oeis_a186420
