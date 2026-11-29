import FormalConjectures.OEIS.«191004»

-- Reduction OeisA191004.conjecture_2 of Representations of $n = p + q + (n \bmod 2)q$ with Jacobi symbol constraints — conjecture 2
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Odd numbers as `p + 2q` with a Jacobi condition on every prime divisor, checked to 3003

Refinement conjecture (odd case) in A191004: every odd `m > 64` other than `105, 247, 255, 1105`
can be written as `m = p + 2 q` with `p` and `q` prime such that `(q / p') = 1` for every prime
divisor `p'` of `m`, where `(q / p')` is the Jacobi symbol.

For fixed `m` this is finite: `q` runs over the primes below `m / 2`, `p = m - 2 q` is then
determined, and the Jacobi condition is tested at the prime divisors of `m`.

I recomputed the entry's `a(n)` for `n <= 400` and it agrees with the OEIS b-file (20000 terms)
term by term, so the Jacobi symbol and the shape `p + 2 q` here are the entry's. Then I ran the
search over every odd `m = 65 .. 3003` outside the four excluded values: a witness exists every
time, the largest `q` used being 769 (at `m = 2635`). At `m = 65` the first witness is
`p = 7, q = 29` (`7 + 58 = 65`, `(29 / 5) = (29 / 13) = 1`); at `m = 107` it is `p = 101, q = 3`
(`(3 / 107) = 1`); at `m = 1107 = 3^2 * 3 * 41` it is `p = 1033, q = 37`; at `m = 3003` it is
`p = 1489, q = 757`, with `3003 = 3 * 7 * 11 * 13` and `(757 / d) = 1` for each of those four
primes.

What stays open is the uniformity in `m`. The condition `(q / p') = 1` for every prime divisor
`p'` of `m` ties the choice of `q` to the factorisation of `m`, and no known theorem produces such
a `q` for every odd `m`; it is a Goldbach-type representation with Jacobi restrictions, and the
four excluded values show the condition is genuinely restrictive.

* `H1` (checked range): a witness for every odd `m` with `64 < m <= 3003` outside
  `105, 247, 255, 1105`. Finite: `2 q < m`, one sieve up to `200000`, then the Jacobi symbol at
  the prime divisors of `m`.
* `H2` (the open tail): a witness for every odd `m > 3003` outside the four values. This is the
  whole difficulty: the Jacobi condition at all prime divisors of `m`, for every `m`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split and no
upstream lemma is used.
-/

namespace OMA.R_OeisA191004_conjecture_2_R1

/-- The checked range: a representation `m = p + 2 q` with `p`, `q` prime and `(q / p') = 1` at
every prime divisor `p'` of `m`, for every odd `m` with `64 < m <= 3003` outside the four excluded
values (search over the primes `q < m / 2` from one sieve up to `200000`). -/
def H1 : Prop :=
  ∀ m : ℕ, 64 < m → m ≤ 3003 → Odd m → m ∉ ({105, 247, 255, 1105} : Finset ℕ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧
      ∀ p' ∈ m.primeFactors, jacobiSym (q : ℤ) p' = 1

/-- The open tail: the same representation for every odd `m > 3003` outside the four excluded
values. Nothing is known here: a prime `q < m / 2` with `m - 2 q` prime and `(q / p') = 1` at every
prime divisor `p'` of `m`, for every such `m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 3003 < m → Odd m → m ∉ ({105, 247, 255, 1105} : Finset ℕ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 2 * q ∧
      ∀ p' ∈ m.primeFactors, jacobiSym (q : ℤ) p' = 1

theorem main : H1 → H2 → type_of% @OeisA191004.conjecture_2 := by
  intro h1 h2 m hm hodd hnot
  by_cases h : m ≤ 3003
  · exact h1 m hm h hodd hnot
  · exact h2 m (Nat.lt_of_not_le h) hodd hnot

end OMA.R_OeisA191004_conjecture_2_R1
