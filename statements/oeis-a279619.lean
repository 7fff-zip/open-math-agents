import Mathlib

/-!
# OEIS A279619: Lucas congruences for the expansion of the A002652 g.f. in powers of the A279618 g.f.

Source: https://oeis.org/A279619
Credit: Sudharsan Rajendiran

A279619 is the expansion of the g.f. of A002652 (theta series of the Kleinian lattice) in powers of
the g.f. of A279618; it is `c_n` in Theorem 6.1 of O'Brien's thesis, and its g.f. is the square root
of the g.f. of A183204. The entry gives the recurrence
`(n+1)^2 a(n+1) = (26 n^2 + 13 n + 2) a(n) + 3 (3n-1)(3n-2) a(n-1)`, `a(0) = 1`, `a(1) = 2`.
The entry conjectures that for any positive integer `n` and any prime `p` with
`p = 0, 1, 2` or `4 (mod 7)` the Lucas congruences hold:
`a(n) = a(n_0) a(n_1) ... a(n_r) (mod p)`, where `n = n_0 + n_1 p + ... + n_r p^r` is the base-`p`
representation of `n`. We state this congruence (the asymptotic conjecture is not stated).

Conventions: `a` is defined over `ℚ` by the recurrence above (its values are integers); the base-`p`
digits are `Nat.digits p n`, and the congruence is stated as
`∃ z : ℤ, a(n) - a(n_0) ... a(n_r) = p z`.
-/

namespace OMA.S_oeis_a279619

/-- A279619(n), via the recurrence
`(n+1)^2 a(n+1) = (26 n^2 + 13 n + 2) a(n) + 3 (3n-1)(3n-2) a(n-1)`. -/
def a : ℕ → ℚ
  | 0 => 1
  | 1 => 2
  | n + 2 =>
    ((26 * ((n : ℚ) + 1) ^ 2 + 13 * ((n : ℚ) + 1) + 2) * a (n + 1) +
      3 * (3 * ((n : ℚ) + 1) - 1) * (3 * ((n : ℚ) + 1) - 2) * a n) / ((n : ℚ) + 2) ^ 2

theorem main :
    ∀ n p : ℕ, 1 ≤ n → p.Prime → (p % 7 = 0 ∨ p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) →
      ∃ z : ℤ, a n - ((Nat.digits p n).map a).prod = (p : ℚ) * (z : ℚ) := by
  sorry

end OMA.S_oeis_a279619
