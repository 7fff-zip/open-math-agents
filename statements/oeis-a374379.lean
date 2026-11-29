import Mathlib

/-!
# OEIS A374379: a primorial-kernel sequence with primes in order

Source: https://oeis.org/A374379
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(1) = 1`, `a(2) = 2`. Let `i = a(n-2)`, `j = a(n-1)`; then for `n > 2`, `a(n)` is the least
novel `k` such that `rad(k) ∤ rad(i*j)` whereas `rad(i*j*k)` is a primorial number (A002110),
where `rad` is A007947 (`1, 2, 3, 5, 4, 6, 10, 7, 9, 20, 14, …`).
Conjecture: a permutation of the natural numbers with primes in order. Both parts are stated.

Conventions:
* `rad m = ∏_{p ∣ m prime} p` (A007947, `rad 1 = 1`).
* The primorial numbers A002110 (`1, 2, 6, 30, 210, …`) are the values `primorial t` of
  Mathlib's `primorial` (the product of the primes `≤ t`), which take exactly these values.
* "Novel" means: positive and different from all earlier terms. The sequence is
  `a : ℕ → ℕ` with offset 1 (`a 0` is ignored), specified relationally; it is determined by
  recursion on `n`, granted that a candidate exists at every step, which the source takes for
  granted.
* "Permutation of the natural numbers": `a` is injective on `n ≥ 1` and every positive integer
  occurs. "Primes in order": if `1 ≤ i < j` and `a i`, `a j` are prime, then `a i < a j`.
-/

namespace OMA.S_oeis_a374379

/-- The squarefree kernel A007947. -/
def rad (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p

/-- `a` satisfies the defining rule of A374379 (offset 1). -/
def IsA374379 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧
    ∀ n : ℕ, 3 ≤ n →
      IsLeast {k : ℕ | 0 < k ∧ (∀ j, 1 ≤ j → j < n → a j ≠ k) ∧
          ¬ rad k ∣ rad (a (n - 2) * a (n - 1)) ∧
          ∃ t : ℕ, rad (a (n - 2) * a (n - 1) * k) = primorial t} (a n)

/-- A374379 is a permutation of the positive integers in which the primes appear in
increasing order. -/
theorem main : ∀ a : ℕ → ℕ, IsA374379 a →
    (Set.InjOn a {n | 1 ≤ n} ∧ ∀ m : ℕ, 0 < m → ∃ n, 1 ≤ n ∧ a n = m) ∧
      ∀ i j : ℕ, 1 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j := by
  sorry

end OMA.S_oeis_a374379
