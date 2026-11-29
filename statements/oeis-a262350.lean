import Mathlib

/-!
# OEIS A262350: primes whose binary expansion begins with the tail of the previous term

Source: https://oeis.org/A262350
Credit: Sudharsan Rajendiran

A262350: a(1) = 2. For n > 1, let s denote the binary string of a(n-1) with the leftmost 1 and
following consecutive 0's removed. Then a(n) is the smallest prime not yet present whose binary
representation begins with s.

The entry states that this sequence is infinite (proved there, via primes in short intervals) and
conjectures that the number of primes that are not in this sequence is infinite. We state both, as a
conjunction: such a sequence exists (every step is well defined), and for every sequence satisfying
the defining rule, infinitely many primes never occur in it.

Conventions: indices start at 1 (offset 1); the value at index 0 is unconstrained. Removing the
leftmost 1 and the following 0's from the binary string of m leaves the binary string of
h = m mod 2^(floor(log2 m)) (the empty string when h = 0). A binary string of p begins with the
binary string of h > 0 iff h * 2^t ≤ p < (h + 1) * 2^t for some t; for h = 0 the same condition holds
for every p, matching the empty prefix.
-/

namespace OMA.S_oeis_a262350

/-- The number whose binary string is that of `m` with the leftmost 1 and the following 0's removed. -/
def tail (m : ℕ) : ℕ := m % 2 ^ Nat.log 2 m

/-- The binary representation of `p` begins with that of `h` (any `p` when `h = 0`). -/
def BeginsWith (h p : ℕ) : Prop := ∃ t : ℕ, h * 2 ^ t ≤ p ∧ p < (h + 1) * 2 ^ t

/-- `a` satisfies the defining rule of A262350 at all indices `n ≥ 1`. -/
def IsA262350 (a : ℕ → ℕ) : Prop :=
  a 1 = 2 ∧ ∀ n, 2 ≤ n →
    IsLeast {p : ℕ | p.Prime ∧ (∀ i, 1 ≤ i → i < n → a i ≠ p) ∧ BeginsWith (tail (a (n - 1))) p}
      (a n)

theorem main :
    (∃ a : ℕ → ℕ, IsA262350 a) ∧
      ∀ a : ℕ → ℕ, IsA262350 a → Set.Infinite {p : ℕ | p.Prime ∧ ∀ n, 1 ≤ n → a n ≠ p} := by
  sorry

end OMA.S_oeis_a262350
