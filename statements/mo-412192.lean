import Mathlib

/-!
# MathOverflow 412192: prime factorization of 744^2 + 744*3 - 196884*2

Source: https://mathoverflow.net/questions/412192
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question observes that 744^2 + 744*3 - 196884*2 = 162000 has only the small primes 2, 3 and 5
in its factorization, and asks whether this is accidental.

Formalization notes:
* The question's "is it accidental" is not formalized. We formalize the explicit arithmetic
  claim the question states: the integer 744^2 + 744*3 - 196884*2 equals 162000, and a prime
  divides it if and only if the prime is 2, 3 or 5.
-/

namespace OMA.S_mo_412192

theorem main : ((744 : ℤ) ^ 2 + 744 * 3 - 196884 * 2 = 162000) ∧
    ∀ p : ℕ, p.Prime → (p ∣ 162000 ↔ p = 2 ∨ p = 3 ∨ p = 5) := by sorry

end OMA.S_mo_412192
