import Mathlib

/-!
# A147800: Minimal value of A007947(m*(5^n-m)) with m coprime to 5

Source: https://oeis.org/A147800
Credit: @xor2k

The catalogue row reads: This is related to the abc conjecture. That sentence is a remark; the abc
conjecture itself is NOT formalized. The assertion of the entry formalized here is its comment
(unattributed comment of the entry; entry by M. F. Hasler, Nov 13 2008):

  All terms of this sequence are even, so one could also consider A147800/2 = 1, 3, 11, 21, 111, 183, ...

i.e. `a(n)` is even for every `n ≥ 1` (offset 1). The second half of that sentence (consider
A147800/2) is a suggestion, not a claim, and is left out.

Conventions:
* A007947 (squarefree kernel, product of the distinct prime divisors) is Mathlib's
  `UniqueFactorizationMonoid.radical` on `ℕ`.
* `a(n)` is the least value of `radical (m * (5^n - m))` over the natural numbers `m` coprime to 5
  with `m < 5^n`, i.e. `0 < m < 5^n` (coprimality excludes `m = 0`), the range in which `5^n - m`
  is positive as in the entry (the PARI program scans `m` in `1 .. (5^n-1)/2`, using the symmetry
  `m <-> 5^n - m`). With `m < 5^n` the natural subtraction is exact. The least value is `sInf` of
  the (nonempty, for `n ≥ 1`) set of values.
* Numeric check: computing `a(n)` from this definition (C program, radical sieve) gives
  2, 6, 22, 42, 222, 366, 2046, 13962, 10626, 79926, 293262 for n = 1..11;
  compared with DATA: identical for all 11 terms.
-/

namespace OMA.S_oeis_a147800

open UniqueFactorizationMonoid

/-- A147800(n): minimal value of `rad(m*(5^n-m))` over `0 < m < 5^n` with `m` coprime to 5. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ m : ℕ, Nat.Coprime m 5 ∧ m < 5 ^ n ∧ radical (m * (5 ^ n - m)) = r}

/-- All terms of A147800 are even. -/
theorem main : ∀ n : ℕ, 1 ≤ n → Even (a n) := by
  sorry

end OMA.S_oeis_a147800
