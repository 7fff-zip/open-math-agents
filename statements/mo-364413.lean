import Mathlib

/-!
# MathOverflow 364413: multiplicative order of the next prime modulo a primorial

Source: https://mathoverflow.net/questions/364413
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

For a prime q and the next prime r, the question asks for the multiplicative order of r modulo
the product of all primes p <= q, i.e. the least k >= 1 with r^k = 1 (mod that product).

Formalization notes:
* This formalizes only the first nine values of that order (the question's sequence, OEIS A333992),
  not a general formula: for (q, r) = (2,3), (3,5), (5,7), (7,11), (11,13), (13,17), (17,19),
  (19,23), (23,29) the orders are 1, 2, 4, 6, 20, 60, 120, 144, 7920.
* The product of the primes <= q is Mathlib's `primorial q`. Each listed triple (q, r, k) is
  asserted to have q and r prime with no prime strictly between them, and k the least positive
  exponent with r^k = 1 modulo `primorial q`.
-/

namespace OMA.S_mo_364413

theorem main : ∀ t ∈ ([(2, 3, 1), (3, 5, 2), (5, 7, 4), (7, 11, 6), (11, 13, 20), (13, 17, 60),
      (17, 19, 120), (19, 23, 144), (23, 29, 7920)] : List (ℕ × ℕ × ℕ)),
    t.1.Prime ∧ t.2.1.Prime ∧ (∀ p, t.1 < p → p < t.2.1 → ¬ p.Prime) ∧
      IsLeast {k : ℕ | 0 < k ∧ t.2.1 ^ k ≡ 1 [MOD primorial t.1]} t.2.2 := by sorry

end OMA.S_mo_364413
