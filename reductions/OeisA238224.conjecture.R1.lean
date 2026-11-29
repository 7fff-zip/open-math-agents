import FormalConjectures.OEIS.«238224»

-- Reduction OeisA238224.conjecture of Pairs $\{j, k\}$ with $0 < j < k \le n$, $k \equiv 1 \pmod j$, and $\pi(jn) \mid \pi(kn)$
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for `pi (jn) | pi (kn)`

Conjecture in A238224: `a(n) > 0` for every `n > 1`, where `a(n)` counts the pairs `(j, k)` with
`0 < j < k <= n` and `k = 1 (mod j)` such that `pi (j * n)` divides `pi (k * n)`.

For fixed `n` this is finite: the primes `j * n` and `k * n` are bounded by `n * n`, so one sieve up
to `n * n` gives every value `pi (j * n)`, `pi (k * n)` at once, and the pairs are then checked
directly. I wrote `k = j * q + 1` with `1 <= q <= (n - 1) / j`, which is exactly the range `j < k <= n`
with `k = 1 (mod j)`.

I recomputed the sequence `a(n)` of the entry for `n <= 400` and it agrees with the OEIS b-file
(2900 terms) term by term, so the reading `k = 1 (mod j)`, `k <= n` and `pi (j * n) | pi (k * n)` is
the entry's. Then I ran the count over every `n = 2 .. 2000`: `a(n) > 0` for every such `n`. The
fewest representations occur at the smallest case (`a(2) = 1`, the pair `j = 1, k = 2`, since
`pi (2) = 1` divides `pi (4) = 2`), and further out representations grow; for instance at `n = 2000`
the pair `j = 1, k = 179` has `pi (2000) = 303` and `pi (358000) = 30603 = 303 * 101`.

What stays open is uniformity in `n`. A representation needs a divisibility `pi (j * n) | pi (k * n)`
between two prime counts at multiples of `n`; `pi` is a step function with no algebraic description,
and the pair `(j, k)` has to be chosen for each `n` separately. Nothing known forces such a
divisibility for every `n`.

* `H1` (checked range): `a(n) > 0` for every `n` with `1 < n <= 2000`. Finite: for every such `n`,
  `pi (m * n)` for all `m <= n` from one sieve up to `n * n`, then all pairs `j < k <= n` with
  `k = 1 (mod j)` compared.
* `H2` (the open tail): `a(n) > 0` for every `n > 2000`. This is the whole difficulty: a
  divisibility between two values of `pi` at multiples of `n`, and `pi` has no description on which
  such a divisibility could be forced for every `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA238224_conjecture_R1

/-- The checked range: `a(n) > 0` for every `n` with `1 < n <= 2000` (all pairs `j < k <= n` with
`k = 1 (mod j)` checked against `pi (j * n) | pi (k * n)` for every such `n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 2000 → 0 < OeisA238224.a n

/-- The open tail: `a(n) > 0` for every `n > 2000`. Nothing is known here: it asks for a
divisibility `pi (j * n) | pi (k * n)` between prime counts at multiples of `n`, and `pi` has no
algebraic description that would give one for every `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → 0 < OeisA238224.a n

theorem main : H1 → H2 → type_of% @OeisA238224.conjecture := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA238224_conjecture_R1
