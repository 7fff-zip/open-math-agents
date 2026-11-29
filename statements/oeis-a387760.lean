import Mathlib

/-!
# OEIS A387760: numbers k such that 64 * 3^k - 1 is prime

Source: https://oeis.org/A387760
Credit: Sudharsan Rajendiran

A387760 lists the numbers `k` such that `64 * 3^k - 1` is prime; A387761 lists those `k` such that
`64 * 3^k + 1` is prime. The entry conjectures that the two sequences intersect exactly at `k = 1`
and `k = 7`, giving the twin prime pairs with centers `2^6 * 3^1 = 192` and `2^6 * 3^7 = 139968`.

We state: the set of `k` for which both `64 * 3^k - 1` and `64 * 3^k + 1` are prime is exactly
`{1, 7}`.

Conventions: `k` ranges over the natural numbers (for `k = 0`, `63` is not prime); subtraction is
in `ℕ` and exact since `64 * 3^k ≥ 1`.
-/

namespace OMA.S_oeis_a387760

theorem main :
    {k : ℕ | (64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime} = {1, 7} := by
  sorry

end OMA.S_oeis_a387760
