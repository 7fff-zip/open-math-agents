import Mathlib

/-!
# OEIS A396869: 4q - floor(2 sqrt(q))^2 for prime powers q

Source: https://oeis.org/A396869
Credit: Sudharsan Rajendiran

A396869(n) = 4q - floor(2 sqrt(q))^2 where q = A246655(n) is the `n`-th prime power. In the comments
Jianing Song (Jun 2026) conjectures that for every `d ≡ 0, 3, 4 (mod 8)` there are only finitely
many solutions `(x, p, n)` to `x^2 + d = 4 p^n` with `p ≥ 3` prime and `n ≥ 3` odd. We state exactly
this.

Conventions: `d` ranges over the nonnegative integers (the values that occur in this context, as
`4q - floor(2 sqrt q)^2 ≥ 0`); `x` ranges over all integers, and the solution set is a set of
triples in `ℤ × ℕ × ℕ`.
-/

namespace OMA.S_oeis_a396869

/-- For every `d ≡ 0, 3, 4 (mod 8)`, the equation `x^2 + d = 4 p^n` has only finitely many
solutions with `p ≥ 3` prime and `n ≥ 3` odd. -/
theorem main :
    ∀ d : ℕ, (d % 8 = 0 ∨ d % 8 = 3 ∨ d % 8 = 4) →
      Set.Finite {s : ℤ × ℕ × ℕ | s.2.1.Prime ∧ 3 ≤ s.2.1 ∧ 3 ≤ s.2.2 ∧ Odd s.2.2 ∧
        s.1 ^ 2 + (d : ℤ) = 4 * (s.2.1 : ℤ) ^ s.2.2} := by
  sorry

end OMA.S_oeis_a396869
