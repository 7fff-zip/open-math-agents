import Mathlib

/-!
# OEIS A198245: Euler primes (Vandiver primes)

Source: https://oeis.org/A198245
Credit: Sudharsan Rajendiran

A198245 lists the primes `p` that divide `E(p - 3)`, where `E(k)` is the `k`-th Euler number.
Mestrovic (2012) computed that only three primes `< 10^7` are in the sequence, but conjectured that
the sequence is infinite.

Conventions: the even-index Euler numbers are `E(0) = 1` and, for `k ≥ 1`,
`∑_{j=0..k} C(2k, 2j) E(2j) = 0` (so `E(2) = -1, E(4) = 5`); `eulerTable k` is the list
`[E(0), E(2), ..., E(2k)]` built by structural recursion and `eulerE k = E(2k)`. For a prime
`p ≥ 3`, `p - 3` is even and `E(p - 3) = eulerE ((p - 3) / 2)`; `p = 2` is excluded since `E(-1)` is
undefined (the data starts 149, 241, 2946901).
-/

namespace OMA.S_oeis_a198245

/-- The list `[E(0), E(2), ..., E(2k)]` of even-index Euler numbers. -/
def eulerTable : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => eulerTable k ++
      [-(∑ j ∈ Finset.range (k + 1),
          ((Nat.choose (2 * (k + 1)) (2 * j) : ℕ) : ℤ) * (eulerTable k).getD j 0)]

/-- The Euler number `E(2k)`. -/
def eulerE (k : ℕ) : ℤ := (eulerTable k).getD k 0

theorem main :
    Set.Infinite {p : ℕ | p.Prime ∧ 3 ≤ p ∧ (p : ℤ) ∣ eulerE ((p - 3) / 2)} := by
  sorry

end OMA.S_oeis_a198245
