import Mathlib

/-!
# OEIS A074980: numbers not of the form m^p - n^q with p, q in {2, 3}

Source: https://oeis.org/A074980
Credit: Sudharsan Rajendiran

A074980 lists the numbers which are not of the form `m^p - n^q` where `p = 2` or `3` and `q = 2` or
`3`. The entry says this is a famous hard problem and that the terms shown are only conjectured
values (checked for squares and cubes through 1.134*10^25). We state the conjecture that the listed
data are correct: the positive integers up to 378 that are not of this form are exactly the 55
listed terms.

Conventions: `m` and `n` are natural numbers (with negative bases, `10 = 3^2 - (-1)^3` would be
representable, contradicting the data); the difference is taken in `ℤ`.
-/

namespace OMA.S_oeis_a074980

/-- `x` is of the form `m^p - n^q` with `m, n` natural numbers and `p, q ∈ {2, 3}`. -/
def Rep (x : ℕ) : Prop :=
  ∃ m n p q : ℕ, (p = 2 ∨ p = 3) ∧ (q = 2 ∨ q = 3) ∧ (m : ℤ) ^ p - (n : ℤ) ^ q = x

theorem main :
    {x : ℕ | 1 ≤ x ∧ x ≤ 378 ∧ ¬ Rep x} =
      ({6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102, 110, 114, 122, 130, 134,
        158, 162, 166, 178, 182, 194, 202, 206, 210, 214, 226, 230, 234, 238, 246, 250, 254,
        258, 266, 274, 278, 290, 302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374, 378} :
        Finset ℕ) := by
  sorry

end OMA.S_oeis_a074980
