import Mathlib

/-!
# More than one perfect power between consecutive primes (OEIS A377466)

Source: https://oeis.org/A377466
Credit: @jarrettbranch

A377466 lists the `k` such that there is more than one perfect power `x` with
`prime(k) < x < prime(k+1)`. Its known terms are
`4, 9, 11, 30, 327, 445, 3512, 7789, 9361, 26519413`. The comments ask: *Is this sequence finite?*,
and note that *The Redmond-Sun conjecture (see A308658) implies that this sequence is finite.*

Conventions:
* `prime(k)` is the `k`-th prime, `prime(1) = 2`, i.e. `Nat.nth Nat.Prime (k-1)`; `k ≥ 1`.
* Perfect powers are `a^b` with `a, b ≥ 2` (the value `1` does not lie between primes anyway).
* `main` states that the sequence is finite.
-/

namespace OMA.S_oeis_a377466

/-- `x` is a perfect power. -/
def IsPerfectPower (x : ℕ) : Prop := ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ x = a ^ b

/-- A377466 is finite. -/
theorem main : {k : ℕ | 1 ≤ k ∧ 1 < Nat.card {x : ℕ // Nat.nth Nat.Prime (k - 1) < x ∧
    x < Nat.nth Nat.Prime k ∧ IsPerfectPower x}}.Finite := by
  sorry

end OMA.S_oeis_a377466
