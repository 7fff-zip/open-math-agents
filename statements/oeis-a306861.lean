import Mathlib

/-!
# OEIS A306861: primes p for which k p k is never prime

Source: https://oeis.org/A306861
Credit: @Timochouk

For a prime `p` and `k ≥ 1`, let `kpk` be the number obtained by writing `k` ones, then the
decimal digits of `p`, then `k` more ones (so `1 7 1` gives `171` and `111 7 111` gives
`1117111`). A306861(n) is the smallest `k` with `kpk` prime for `p = prime(n)`, or `-1` if no
such `k` exists. It starts `-1, 1, 1, 3, -1, 3, 1, 21, 1, 1, 2, -1, …`. For `p = 2, 11, 37, 101`
the number `kpk` is composite for every `k` (e.g. by a covering congruence for `37`). The entry
records the conjecture

  there are infinitely many `-1` terms in this sequence,

that is, infinitely many primes `p` such that `kpk` is composite for every `k ≥ 1`.

Conventions. `repunit k = (10^k - 1) / 9` is the number written with `k` ones, and
`kpk = repunit k * 10^(d + k) + p * 10^k + repunit k`, where `d` is the number of decimal
digits of `p`. `k` ranges over `k ≥ 1` (for `k = 0` the number is `p` itself). These definitions
reproduce the terms of A306861 for the first `30` primes (checked by computer).

This file only states the conjecture; it proves nothing.
-/

namespace OMA.S_oeis_a306861

/-- The number written with `k` decimal ones. -/
def repunit (k : ℕ) : ℕ := (10 ^ k - 1) / 9

/-- `wrap k p` is `kpk`: `k` ones, then the decimal digits of `p`, then `k` ones. -/
def wrap (k p : ℕ) : ℕ :=
  repunit k * 10 ^ ((Nat.digits 10 p).length + k) + p * 10 ^ k + repunit k

/-- The conjecture of A306861: infinitely many primes `p` have `kpk` composite (not prime) for
every `k ≥ 1`, i.e. infinitely many terms are `-1`. -/
theorem main : {p : ℕ | p.Prime ∧ ∀ k : ℕ, 1 ≤ k → ¬ (wrap k p).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a306861
