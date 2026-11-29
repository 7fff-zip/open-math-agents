import Mathlib

/-!
# A251728: Semiprimes p*q for which p <= q < p^2.

Source: https://oeis.org/A251728
Credit: @sobrien032

Definition (Antti Karttunen, 2014; OEIS offset `1,1`): A251728 lists, in increasing order,
the products `p * q` of two primes with `p ≤ q < p^2`. In particular, prime squares are
included. `IsTerm` is membership in this sequence, and `a n` is its `n`-th term for `n ≥ 1`,
starting with `a 1 = 4`. The set of terms is infinite because it contains all prime squares.

`prime n` is the `n`-th prime for `n ≥ 1`, with `prime 1 = 2` and `Nat.nth` indexed from zero.
A054272 has first index 1 and counts primes in the closed interval `[prime n, (prime n)^2]`.
Thus its value is the count at or below the upper endpoint minus the count strictly below
the lower endpoint. A003961 has first index 1 and replaces every prime factor of its input
with the next prime, preserving multiplicity. The empty product at input 1 is 1.

The conjecture:
“Assuming that A054272(n), the number of primes in interval [p(n), p(n)^2], is nondecreasing
(implied for example if Legendre's or Brocard's conjecture is true), it follows that for any
a(n), A003961(a(n)) is also in sequence. In other words, whenever prime(i)*prime(j) is in the
sequence, then so is also prime(i+1)*prime(j+1).”

The hypothesis is nondecreasingness on positive indices. The parenthetical gives examples
of sufficient conditions for that hypothesis. The two descriptions of the closure are
both stated, with positive prime indices in either order in the product formulation.

The entry separately mentions the settled semiprimes in A083221 from level A251719 downward,
their decomposition into A003961 orbits from A251724, and the limit
`n * log(a(n)) / a(n) → log(2)`.
-/

namespace OMA.S_oeis_a251728

/-- The `n`-th prime, with first index 1. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- Membership in A251728. The two prime factors may be equal. -/
def IsTerm (m : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p ^ 2 ∧ m = p * q

/-- The `n`-th term of A251728, with first index 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

/-- A054272(n), the number of primes in the closed prime-to-prime-square interval. -/
noncomputable def a054272 (n : ℕ) : ℕ :=
  Nat.primeCounting (prime n ^ 2) - Nat.primeCounting' (prime n)

/-- A003961(m), obtained by moving each prime factor to the next prime. -/
noncomputable def a003961 (m : ℕ) : ℕ :=
  (m.primeFactorsList.map (fun p => prime (Nat.primeCounting' p + 2))).prod

theorem main :
    (∀ i j : ℕ, 1 ≤ i → i ≤ j → a054272 i ≤ a054272 j) →
      (∀ n : ℕ, 1 ≤ n → IsTerm (a003961 (a n))) ∧
      (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → IsTerm (prime i * prime j) →
        IsTerm (prime (i + 1) * prime (j + 1))) := by
  sorry

end OMA.S_oeis_a251728
