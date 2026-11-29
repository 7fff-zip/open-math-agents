import FormalConjectures.OEIS.«237578»

-- Reduction OeisA237578.conjecture_1 of Primes of the form $\pi(k n)$
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for a prime value `pi (k * n)`

Conjecture in A237578: `a(n) > 0` for every `n > 2`, where `a(n)` counts the `k` with `1 <= k < n`
such that `pi (k * n)` is prime.

For fixed `n` this is finite: `k * n <= n^2`, so one sieve up to `n^2` gives every `pi (k * n)`
at once, and primality of the value is read off the same sieve.

I recomputed the sequence `a(n)` of the entry for `n <= 400` and it agrees with the OEIS b-file
(2500 terms) term by term, so the range `1 <= k < n` and the condition "`pi (k * n)` prime" are the
entry's. Then I ran the count over every `n = 3 .. 2000`: `a(n) > 0` throughout. The value is 1
exactly at `n = 5` and `n = 8` and `n = 13` among the small cases (`n = 5` with `k = 1`:
`pi (5) = 3` prime; `n = 8` with `k = 4`: `pi (32) = 11` prime; `n = 13` with `k = 10`:
`pi (130) = 31` prime), and it grows afterwards; at `n = 2000` there are 158 such `k`, the first
`k = 5` giving `pi (10000) = 1229`.

What stays open is uniformity in `n`. `pi (k * n)` is a prime count at a multiple of `n`, and a
prime count takes a prime value only sporadically; `pi` has no algebraic description, and nothing
known guarantees that among the `n - 1` numbers `pi (n), pi (2n), ..., pi ((n-1) n)` one is prime
for every `n`.

* `H1` (checked range): `a(n) > 0` for every `n` with `2 < n <= 2000`. Finite: one sieve up to
  `2000^2 = 4 * 10^6`, then `pi (k * n)` for every `k < n` tested for primality, for each such `n`.
* `H2` (the open tail): `a(n) > 0` for every `n > 2000`. This is the whole difficulty: a prime
  value of `pi` at some multiple of `n` for every `n`, with `pi` given only as a step function.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA237578_conjecture_1_R1

/-- The checked range: `a(n) > 0` for every `n` with `2 < n <= 2000` (every `k < n` with `pi (k * n)`
prime counted, with `k * n <= n^2` from one sieve). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 2000 → 0 < OeisA237578.a n

/-- The open tail: `a(n) > 0` for every `n > 2000`. Nothing is known here: a prime value of `pi` at
some multiple of `n` for every `n`, and `pi` has no algebraic description that would force one. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → 0 < OeisA237578.a n

theorem main : H1 → H2 → type_of% @OeisA237578.conjecture_1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA237578_conjecture_1_R1
