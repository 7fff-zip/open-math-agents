import Mathlib

/-!
# A147799: Minimal value of A007947(m*(7^n-m)) with m coprime to 7

Source: https://oeis.org/A147799
Credit: @xor2k

The catalogue row reads: This is related to the abc conjecture. That sentence is a remark; the abc
conjecture itself is NOT formalized. The assertion of the entry formalized here is its comment
(unattributed comment of the entry; entry by M. F. Hasler, Nov 13 2008):

  All terms of this sequence are even, so one could also consider A147799/2 = 3, 3, 15, 15, 141,
  1131, 8517, 18003, 35535, ... So far these terms are also multiples of 3, but this might be a
  coincidence.

i.e. `a(n)` is even for every `n ≥ 1` (offset 1). Left out: the suggestion to consider A147799/2
(not a claim), and the numerical observation that the known terms are multiples of 3, which the
comment itself does not claim in general (this might be a coincidence).

Conventions:
* A007947 (squarefree kernel, product of the distinct prime divisors) is Mathlib's
  `UniqueFactorizationMonoid.radical` on `ℕ`.
* `a(n)` is the least value of `radical (m * (7^n - m))` over the natural numbers `m` coprime to 7
  with `m < 7^n`, i.e. `0 < m < 7^n` (coprimality excludes `m = 0`), the range in which `7^n - m`
  is positive as in the entry (the PARI program scans `m` in `1 .. (7^n-1)/2`, using the symmetry
  `m <-> 7^n - m`). With `m < 7^n` the natural subtraction is exact. The least value is `sInf` of
  the (nonempty, for `n ≥ 1`) set of values.
* Numeric check: computing `a(n)` from this definition (C program, radical sieve) gives
  6, 6, 30, 30, 282, 2262, 17034, 36006, 71070 for n = 1..9;
  compared with DATA: identical for all 9 terms.
-/

namespace OMA.S_oeis_a147799

open UniqueFactorizationMonoid

/-- A147799(n): minimal value of `rad(m*(7^n-m))` over `0 < m < 7^n` with `m` coprime to 7. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ m : ℕ, Nat.Coprime m 7 ∧ m < 7 ^ n ∧ radical (m * (7 ^ n - m)) = r}

/-- All terms of A147799 are even. -/
theorem main : ∀ n : ℕ, 1 ≤ n → Even (a n) := by
  sorry

end OMA.S_oeis_a147799
