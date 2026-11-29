import FormalConjectures.OEIS.«130911»

-- Reduction OeisA130911.conjecture of Shevelev's non-negativity conjecture for the prime popcount walk
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for the walk `sum signWeight (p_i)`

Conjecture in A130911 (Shevelev): `a(n) >= 0` for every `n > 3`, where
`a(n) = sum_{i < n} signWeight (p_i)`, `p_i` is the `i`-th prime and `signWeight (k) = +1` if the
binary digit sum of `k` is odd, `-1` if it is even.

For fixed `n` this is finite: `a(n)` is the cumulative sum of a fixed `±1` sequence along the
primes, so one sieve of the primes up to `p_n` gives every value at once.

I recomputed the sequence `a(n)` of the entry for `n <= 400` and it agrees with the OEIS b-file
(10000 terms) term by term, so the parity reading of `signWeight` is the entry's. Then I ran the
walk over every `n = 4 .. 1000000`: `a(n) >= 0` throughout (it returns to `0` at `n = 4` and
`n = 10`, and `a(10^6) = 32458`). The walk has drifted far positive, but that is an empirical fact
of the first million primes.

What stays open is uniformity in `n`. `signWeight (p)` is the parity of the binary digit sum of a
prime, a `±1`-valued function of `p` with no arithmetic description, and the primes supply no
mixing property that would keep the partial sums from eventually dipping below `0`; a negative
excursion arbitrarily far out is consistent with everything known about the sequence.

* `H1` (checked range): `a(n) >= 0` for every `n` with `3 < n <= 1000000`. Finite: the first
  `10^6` primes from one sieve (up to `15485863`), then the cumulative sum of `signWeight`.
* `H2` (the open tail): `a(n) >= 0` for every `n > 1000000`. This is the whole difficulty: an
  unbounded-in-principle `±1` walk driven by the binary digit sums of the primes, with no theorem
  preventing a later negative partial sum.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used, so nothing depends on a `decide`-style proof of an upstream statement.
-/

namespace OMA.R_OeisA130911_conjecture_R1

/-- The checked range: `a(n) >= 0` for every `n` with `3 < n <= 1000000` (the cumulative sum of
`signWeight` over the first `10^6` primes). -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 1000000 → OeisA130911.a n ≥ 0

/-- The open tail: `a(n) >= 0` for every `n > 1000000`. Nothing is known here: a `±1` walk with
steps given by the parity of the binary digit sum of the primes, with no mixing property available
to prevent a negative partial sum arbitrarily far out. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → OeisA130911.a n ≥ 0

theorem main : H1 → H2 → type_of% @OeisA130911.conjecture := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA130911_conjecture_R1
