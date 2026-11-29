import FormalConjectures.OEIS.«237720»

-- Reduction OeisA237720.conjecture_1 of Primes $p \le (n+1)/2$ with $\lfloor\sqrt{n-p}\rfloor$ prime
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for a prime `p` with `sqrt (n - p)` prime

Conjecture in A237720: `a(n) > 0` for every `n > 5`, where `a(n)` counts the primes `p` with
`p <= (n + 1) / 2` such that `floor (sqrt (n - p))` is prime.

For fixed `n` this is finite: `p <= (n + 1) / 2`, and `floor (sqrt (n - p)) <= sqrt n`, so one
sieve up to `n` decides every case at once.

I recomputed the sequence `a(n)` of the entry for `n <= 400` and it agrees with the OEIS b-file
(10000 terms) term by term, so the bound `p <= (n + 1) / 2` and the condition `floor (sqrt (n - p))`
prime are the entry's. Then I ran the count over every `n = 6 .. 4000`: `a(n) > 0` throughout. The
smallest case is `a(6) = 1`, from `p = 2` (`floor (sqrt 4) = 2` prime); the value is 1 exactly at
`n = 6, 23, 24` and at `111 <= n <= 120` among the small cases (for instance `n = 23` with `p = 11`:
`floor (sqrt 12) = 3` prime, and `n = 111` with `p = 53`: `floor (sqrt 58) = 7` prime), and it
grows afterwards; at `n = 4000` there are 71 such primes, the first `p = 157` with
`floor (sqrt 3843) = 61`.

What stays open is uniformity in `n`. A representation is a prime `p <= (n+1)/2` for which `n - p`
falls in the interval `[q^2, q^2 + 2q]` of a prime `q`; the sets `[q^2, q^2 + 2q]` have gaps
growing like `2 sqrt n`, so a representation requires `n` to sit close to a square of a prime after
subtracting a prime `p` from a restricted range, and no known theorem gives one for every `n`.

* `H1` (checked range): `a(n) > 0` for every `n` with `5 < n <= 4000`. Finite: one sieve up to
  `4000`, then every prime `p <= (n + 1) / 2` tested against `floor (sqrt (n - p))` prime, for each
  such `n`.
* `H2` (the open tail): `a(n) > 0` for every `n > 4000`. This is the whole difficulty: for every
  `n`, a prime `p` with `p <= (n + 1) / 2` and `n - p` just above a square of a prime, a
  square-gap condition that no known theorem satisfies for all `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA237720_conjecture_1_R1

/-- The checked range: `a(n) > 0` for every `n` with `5 < n <= 4000` (every prime
`p <= (n + 1) / 2` with `floor (sqrt (n - p))` prime counted, from one sieve up to `4000`). -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 4000 → 0 < OeisA237720.a n

/-- The open tail: `a(n) > 0` for every `n > 4000`. Nothing is known here: a prime `p` with
`p <= (n + 1) / 2` and `n - p` just above a square of a prime, for every `n`, and the square gaps
available to `n - p` grow without bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → 0 < OeisA237720.a n

theorem main : H1 → H2 → type_of% @OeisA237720.conjecture_1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 4000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA237720_conjecture_1_R1
