import Mathlib

/-!
# A247477: Largest m such that n/m + n divides (n/m)^(n/m) + n, (n/m)^n + n/m and n^(n/m) + n/m, or 0 if no such m exists.

Source: https://oeis.org/A247477
Credit: @joaonevess

The entry calls `m` a *superdivisor* of `n` if `n/m + n` divides `(n/m)^(n/m) + n`,
`(n/m)^n + n/m` and `n^(n/m) + n/m`; `a(n)` (offset 1) is the largest superdivisor of `n`, or 0 if
`n` has none. A comment of the entry states:

*Conjecture: smallest k such that k/m = n and k/m + k divides (k/m)^(k/m) + k, (k/m)^k + k/m,
k^(k/m) + k/m, or 0 if no such k exists: 2, 1, 10, 0, 36, 0, 78, 0, 136, 0, 210, 0, 312, 0, 406,
0, ...*

How it is read:
* The comment describes the sequence `b(n)` = the smallest `k >= 1` whose largest superdivisor
  `a(k)` is `n`, or 0 if there is no such `k`, for `n = 0, 1, 2, ...`. This is the only reading that
  fits the listed terms: `b(0) = 2` (`a(2) = 0`, `a(1) = 1`), `b(1) = 1`, `b(2) = 10`, and `0` at
  every odd `n >= 3`. (Read literally, *k/m = n* with `n` the cofactor `k/m` gives 0 at `n = 2`,
  since `2 + 2m` never divides `4 + 2m`, not the listed 10.)
* The claim is that the first sixteen terms `b(0), ..., b(15)` are the listed ones.
* A superdivisor is a positive divisor `m` of `n` (the entry's PARI program runs over the divisors
  of `n`), so `n/m` is exact division. `a(n)` is computed as the supremum over `1 <= m <= n`, which
  is 0 on the empty set, the convention *0 if no such m exists*. `b` is the infimum of a set of
  naturals; `sInf` of the empty set is 0, the convention *0 if no such k exists*.

Data check: `a(1), ..., a(94)` evaluated with `#eval` equal the 94 terms of the DATA line, and a
bounded search for `b(0), ..., b(15)` over `k <= 600` returns
`2, 1, 10, 0, 36, 0, 78, 0, 136, 0, 210, 0, 300, 0, 406, 0`.
-/

namespace OMA.S_oeis_a247477

/-- `m` is a superdivisor of `n`: a positive divisor `m` of `n` such that `n/m + n` divides
`(n/m)^(n/m) + n`, `(n/m)^n + n/m` and `n^(n/m) + n/m`. -/
def IsSuperdivisor (n m : ℕ) : Prop :=
  0 < m ∧ m ∣ n ∧ (n / m + n) ∣ (n / m) ^ (n / m) + n ∧ (n / m + n) ∣ (n / m) ^ n + n / m ∧
    (n / m + n) ∣ n ^ (n / m) + n / m

instance (n : ℕ) : DecidablePred (IsSuperdivisor n) := fun m => by
  unfold IsSuperdivisor; infer_instance

/-- A247477: the largest superdivisor of `n`, or 0 if `n` has none. -/
def a (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (IsSuperdivisor n)).sup id

/-- The sequence of the comment: the smallest `k >= 1` with `a(k) = n`, or 0 if there is none. -/
noncomputable def b (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ a k = n}

/-- The conjectured first sixteen terms `b(0), ..., b(15)`. -/
theorem main :
    (List.range 16).map b = [2, 1, 10, 0, 36, 0, 78, 0, 136, 0, 210, 0, 312, 0, 406, 0] := by
  sorry

end OMA.S_oeis_a247477
