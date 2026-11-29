import Mathlib

/-!
# OEIS A394258: largest prime less than the n-th prime-complete number

Source: https://oeis.org/A394258
Credit: Sudharsan Rajendiran

An integer is prime-complete if it has at least one prime divisor and its prime divisors form a
complete contiguous set from 2 to its greatest prime divisor (2, 4, 6, 8, 12, 16, 18, ...).
A394258(n) (offset 2) is the largest prime less than the `n`-th prime-complete number:
3, 5, 7, 11, 13, 17, 23, 29, 31, 31, 47, ... The OEIS entry conjectures that a double (two
prime-complete numbers in one prime gap, i.e. a repeated value of the sequence) occurs only for the
shared previous primes 31, 89, 479 and 4603, and that no triple occurs.

Conventions: `m` is prime-complete if `1 < m` and every prime `q` not exceeding some prime divisor
`p` of `m` also divides `m`. The previous prime of `m ≥ 3` is the `sSup` of the primes `< m`. Since
the first prime-complete number is 2 (which has no smaller prime), the sequence is indexed over the
prime-complete `m > 2`. The conjecture is stated as: for every prime `q`, the set of prime-complete
`m > 2` whose previous prime is `q` has at most 2 elements, and exactly 2 if and only if `q` is one
of 31, 89, 479, 4603.
-/

namespace OMA.S_oeis_a394258

/-- `m` is prime-complete: its prime divisors are exactly the primes from 2 up to its largest one. -/
def PrimeComplete (m : ℕ) : Prop :=
  1 < m ∧ ∀ p q : ℕ, p.Prime → q.Prime → q ≤ p → p ∣ m → q ∣ m

/-- The largest prime less than `m`. -/
noncomputable def prevPrime (m : ℕ) : ℕ :=
  sSup {p : ℕ | p.Prime ∧ p < m}

/-- The prime-complete numbers `m > 2` whose previous prime is `q`
(the indices where A394258 takes the value `q`). -/
def fiber (q : ℕ) : Set ℕ :=
  {m : ℕ | 2 < m ∧ PrimeComplete m ∧ prevPrime m = q}

theorem main :
    ∀ q : ℕ, q.Prime →
      (fiber q).ncard ≤ 2 ∧ ((fiber q).ncard = 2 ↔ q = 31 ∨ q = 89 ∨ q = 479 ∨ q = 4603) := by
  sorry

end OMA.S_oeis_a394258
