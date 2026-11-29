import Mathlib

/-!
# OEIS A179538: Shevelev's conjecture on record values of A003558

Source: https://oeis.org/A179538
Credit: @max-otc

Claim: the terms 2n+1 (n ≥ 1) at which A003558(n) attains a record value are all primes,
except for a finite set of squares of primes.
Conventions: A003558(n) is the least m > 0 with 2^m ≡ ±1 (mod 2n+1). A record at n ≥ 1 means
A003558(n) is strictly greater than A003558(j) for all 1 ≤ j < n.
The conjecture is stated as: there is a finite set S of squares of primes such that every term
is prime or lies in S.
-/

namespace OMA.S_oeis_a179538

/-- A003558(n): least m > 0 with 2^m ≡ 1 or -1 (mod 2n+1). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ((2 ^ m) % (2 * n + 1) = 1 % (2 * n + 1) ∨ (2 ^ m + 1) % (2 * n + 1) = 0)}

/-- k is a term of A179538: k = 2n+1 with n ≥ 1 and a n a strict record among indices ≥ 1. -/
def IsTerm (k : ℕ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ k = 2 * n + 1 ∧ ∀ j : ℕ, 1 ≤ j → j < n → a j < a n

theorem main : ∃ S : Finset ℕ, (∀ k ∈ S, ∃ p : ℕ, p.Prime ∧ k = p ^ 2) ∧
    ∀ k : ℕ, IsTerm k → k.Prime ∨ k ∈ S := by
  sorry

end OMA.S_oeis_a179538
