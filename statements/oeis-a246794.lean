import Mathlib

/-!
# A246794: `a(n) = A246785(A005669(n))`

Source: https://oeis.org/A246794

Conjecture (Farideh Firoozbakht, Oct 25 2014): for every `n`, `a(n)` is positive.

The sequence has offset 2, so, as the entry lists it, the conjecture is

  for every `n ≥ 2`, `A246785 (A005669 n) > 0`.

All four ingredients are transcribed from their own OEIS entries:

* `A182134 n` is the number of primes `q` with `prime(n) < q < prime(n)^(1 + 1/n)`, where
  `prime(n)` is the `n`-th prime (`prime(1) = 2`); the entry's PARI code computes it as
  `primepi(prime(n)^(1+1/n)) - n`.  The strict inequality `q < prime(n)^(1+1/n)` is stated here
  in integers as `q ^ n < prime(n) ^ (n + 1)`, which is equivalent since `q, n ≥ 1` and
  `prime(n)^(1+1/n)` is never an integer for `n ≥ 2` (a prime is not a proper perfect power).
* `A005669 n` is the index of the prime at which the `n`-th record gap between consecutive
  primes starts (offset 1): the increasing enumeration of the positions `k` at which
  `p(k+1) - p(k)` exceeds all earlier gaps.  Record gaps are unbounded (the factorial argument),
  so this enumeration is infinite and `a005669` is the genuine sequence; `Nat.nth` returns the
  `(n-1)`-st such position, and `+ 1` restores the offset.
* `A246785 n` is the least `m > 0` such that `A182134 (n - m) = m`, or `0` when there is none.
  The entry's Haskell program scans `m` over `[1 .. n-1]`, which is what the definition below
  does (the least such `m`, `0` if the range is empty).
* `A246794 n = A246785 (A005669 n)`.

Checked out of band (Python, mirroring these definitions term by term): the definitions reproduce
`A182134` and `A246785` for all `n ≤ 10000` against the b-files of those two entries, and reproduce
all `22` terms of A246794 that are within reach of those b-files (`n = 2 … 23`).

The companion conjecture of A246795 (`A246793 (A005669 n) > 0` for all `n`) is not stated here:
the entry's data for A246793 does not agree with the program printed in that entry, so the intended
arithmetic of A246793 is not pinned down by the entry.

Credit: @trnorga
-/

namespace OMA.S_oeis_a246794

/-- `p k` is the `(k+1)`-st prime, 0-indexed: `p 0 = 2`. -/
noncomputable def p (k : ℕ) : ℕ := Nat.nth Nat.Prime k

/-- `prime n` is the `n`-th prime in OEIS indexing: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := p (n - 1)

/-- The gap `p(k+1) - p(k)` following the `k`-th prime (0-indexed). -/
noncomputable def gap (k : ℕ) : ℕ := p (k + 1) - p k

/-- `k` starts a record gap when `gap k` is larger than every earlier gap. -/
noncomputable def IsRecordGap (k : ℕ) : Prop := ∀ i < k, gap i < gap k

/-- OEIS A005669 (offset 1): the index of the prime where the `n`-th largest gap occurs. -/
noncomputable def a005669 (n : ℕ) : ℕ := Nat.nth IsRecordGap (n - 1) + 1

/-- OEIS A182134: the number of primes `q` with `prime(n) < q < prime(n) ^ (1 + 1/n)`, i.e. with
`prime(n) < q` and `q ^ n < prime(n) ^ (n + 1)`. -/
noncomputable def a182134 (n : ℕ) : ℕ :=
  ((Finset.range (prime n ^ (n + 1) + 1)).filter
      (fun q => prime n < q ∧ q ^ n < prime n ^ (n + 1) ∧ q.Prime)).card

/-- OEIS A246785: the least `m > 0` with `A182134 (n - m) = m` and `m ≤ n - 1`, else `0`. -/
noncomputable def a246785 (n : ℕ) : ℕ :=
  let S := (Finset.Icc 1 (n - 1)).filter (fun m => a182134 (n - m) = m)
  if h : S.Nonempty then S.min' h else 0

/-- OEIS A246794, offset 2: `a n = A246785 (A005669 n)`. -/
noncomputable def a (n : ℕ) : ℕ := a246785 (a005669 n)

/-- A246794: for every `n`, `a(n)` is positive. -/
theorem main : ∀ n : ℕ, 2 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a246794
