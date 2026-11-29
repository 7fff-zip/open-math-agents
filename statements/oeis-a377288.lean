import Mathlib

/-!
# Exactly two prime powers strictly between consecutive primes (OEIS A377288)

Source: https://oeis.org/A377288
Credit: @jarrettbranch

A377288 lists the numbers `k` such that there are exactly two prime powers between `prime(k)+1` and
`prime(k+1)-1`. Its known terms are `4, 9, 30, 327, 3512`, and the comments ask: *Is this sequence
finite?*

Conventions:
* `prime(k)` is the `k`-th prime, `prime(1) = 2`, i.e. `Nat.nth Nat.Prime (k-1)`; `k ≥ 1`.
* Prime powers are `p^e` with `p` prime and `e ≥ 1` (`IsPrimePow`); the range is inclusive.
* `main` states that the sequence is finite.
-/

namespace OMA.S_oeis_a377288

/-- The number of prime powers in `[prime(k)+1, prime(k+1)-1]`. -/
noncomputable def count (k : ℕ) : ℕ :=
  ((Finset.Icc (Nat.nth Nat.Prime (k - 1) + 1) (Nat.nth Nat.Prime k - 1)).filter
    fun x => IsPrimePow x).card

/-- A377288 is finite. -/
theorem main : {k : ℕ | 1 ≤ k ∧ count k = 2}.Finite := by
  sorry

end OMA.S_oeis_a377288
