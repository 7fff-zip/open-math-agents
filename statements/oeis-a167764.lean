import Mathlib

/-!
# Divisibility of prime concatenations

Source: https://oeis.org/A167764
Credit: @stoyanov-x

For each `n`, OEIS A167764 records the first `k` for which `prime(n + 1)`
divides the decimal concatenation of the first `k` primes. The source
conjectures that this sequence is infinite.

Existence of a suitable `k` for every `n` is stated directly below.
-/

namespace OMA.S_oeis_a167764

/-- The `n`-th prime under the OEIS offset convention `prime(1) = 2`. -/
noncomputable def prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- Decimal concatenation of two natural numbers. -/
def concat (a b : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 b) ++ Nat.digits 10 a)

/-- The concatenation of `prime(1), prime(2), ..., prime(k)`. -/
noncomputable def primeConcat (k : ℕ) : ℕ :=
  (List.finRange k).foldl (fun acc i => concat acc (prime (i + 1))) 0

/-- **OEIS A167764 conjecture.** For every `n`, some initial block of primes
has a concatenation divisible by `prime(n + 1)`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ prime (n + 1) ∣ primeConcat k := by
  sorry

end OMA.S_oeis_a167764
