import Mathlib

/-!
# Prime-prefix sums divisible by each prime

Source: https://oeis.org/A167790
Credit: @stoyanov-x

For each prime `prime(n)`, OEIS A167790 records the first prefix length `k`
for which the sum of the first `k` primes equals `t * prime(n)` with `t > 1`.
The source conjectures that this sequence is infinite.

Existence of such a prefix for every `n` is exactly the assertion that the
recorded values never terminate. It is stated directly below.
-/

namespace OMA.S_oeis_a167790

/-- The `n`-th prime under the OEIS offset convention `prime(1) = 2`. -/
noncomputable def prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- The sum of the first `k` primes. -/
noncomputable def primePrefixSum (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, prime (i + 1)

/-- **OEIS A167790 conjecture.** Every prime occurs as a nontrivial divisor of
some nonempty prefix sum of the primes. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧
        prime n < primePrefixSum k := by
  sorry

end OMA.S_oeis_a167790
