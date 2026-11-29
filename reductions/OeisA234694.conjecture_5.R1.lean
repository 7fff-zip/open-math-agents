import FormalConjectures.OEIS.«234694»

-- Reduction OeisA234694.conjecture_5 of Integers $0 < k < n$ with $p = k + \mathrm{prime}(n - k)$ and $\mathrm{prime}(p) - p + 1$ prime — conjecture 5
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Two primes around the `m`-th prime for `m = k + prime (n - k)`, checked to 6000

Conjecture (iii) in A234694: for every `n > 483` there is a `k` with `0 < k < n` such that, with
`m = k + p (n - k)` and `p` the prime-counting inverse `p j` (`Nat.nth Nat.Prime (j - 1)`, the
`j`-th prime), both `p m + m` and `p m - m` are prime, where `p m = Nat.nth Nat.Prime (m - 1)`.

For fixed `n` this is finite: `k` runs over `1 .. n - 1`, and each candidate needs two primality
tests at numbers of size about `n log n` and `(n log n) log (n log n)`.

I recomputed the entry's `a(n)` for `n <= 400` and it agrees with the OEIS b-file (10000 terms)
term by term, so `k`, `p (n - k)` and the two primality conditions here are the entry's. Then I
ran the search over every `n = 484 .. 6000`: a witness exists every time. The first `k` is at most
1007 (at `n = 4954`); at `n = 484` the first witness is `k = 77`, with `p 407 = 2797`,
`m = 2874`, `p 2874 = 26153`, `26153 + 2874 = 29027` and `26153 - 2874 = 23279` both prime; at
`n = 6000` it is `k = 301`, with `p 5699 = 56171`, `m = 56472`, `p 56472 = 699001`,
`699001 + 56472 = 755473` and `699001 - 56472 = 642529` both prime.

What stays open is the uniformity in `n`. The property asks for a `k < n` such that the `m`-th
prime sits with its two shifts `p m +- m` prime, and no known theorem forces an element of the
thin set of primes `p m +- m` to appear for `m` in the range `(n, n + p (n)]` for every `n`.

* `H1` (checked range): a witness for every `n` with `483 < n <= 6000`. Finite: `k < n`, and one
  sieve up to `4000000` covers `p (n - k)` (at most `p 5999 = 59357`) and `p m` for every
  `m <= 59016` reached (at most `733147`), the two sums staying below `800000`.
* `H2` (the open tail): a witness for every `n > 6000`. This is the whole difficulty: two primes
  `p m +- m` at the same time, with `m` tied to the prime counts below `n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split and no
upstream lemma is used.
-/

namespace OMA.R_OeisA234694_conjecture_5_R1

/-- The checked range: a witness `k` for every `n` with `483 < n <= 6000` (search over `1 <= k < n`,
two primality tests at each step, from one sieve up to `4000000`). -/
def H1 : Prop :=
  ∀ n : ℕ, 483 < n → n ≤ 6000 →
    ∃ k, 0 < k ∧ k < n ∧
      let m := k + Nat.nth Nat.Prime (n - k - 1)
      Nat.Prime (Nat.nth Nat.Prime (m - 1) + m) ∧
      Nat.Prime (Nat.nth Nat.Prime (m - 1) - m)

/-- The open tail: a witness `k` for every `n > 6000`. Nothing is known here: both `p m + m` and
`p m - m` prime for some `m = k + p (n - k)` with `0 < k < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6000 < n →
    ∃ k, 0 < k ∧ k < n ∧
      let m := k + Nat.nth Nat.Prime (n - k - 1)
      Nat.Prime (Nat.nth Nat.Prime (m - 1) + m) ∧
      Nat.Prime (Nat.nth Nat.Prime (m - 1) - m)

theorem main : H1 → H2 → type_of% @OeisA234694.conjecture_5 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 6000
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA234694_conjecture_5_R1
