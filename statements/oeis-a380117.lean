import Mathlib

/-!
# OEIS A380117: a(n) = n - A380118(n)

Source: https://oeis.org/A380117
Credit: Sudharsan Rajendiran

A380118(n) = `Sum_(k=1..n) (A014963(k) - A061397(k))`, where A014963(k) is `p` if `k` is a power of
a prime `p` and `1` otherwise (that is, `exp(Lambda(k))`), and A061397(k) is `k` if `k` is prime and
`0` otherwise. A380117(n) = `n - A380118(n)` for `n >= 1`. The entry conjectures that the sign of
the terms changes infinitely often.

Conventions: the sequence is computed over `ℤ`; since the sequence also takes the value `0`, the
sign changing infinitely often is stated as: there are infinitely many `n >= 1` with `a(n) > 0` and
infinitely many `n >= 1` with `a(n) < 0`.
-/

namespace OMA.S_oeis_a380117

/-- A014963(k): `p` if `k` is a power of the prime `p`, otherwise `1`. -/
def expMangoldt (k : ℕ) : ℤ :=
  if IsPrimePow k then (k.minFac : ℤ) else 1

/-- A061397(k): `k` if `k` is prime, otherwise `0`. -/
def primeOrZero (k : ℕ) : ℤ :=
  if k.Prime then (k : ℤ) else 0

/-- A380117(n) = `n - Sum_(k=1..n) (A014963(k) - A061397(k))`. -/
def a (n : ℕ) : ℤ :=
  (n : ℤ) - ∑ k ∈ Finset.Icc 1 n, (expMangoldt k - primeOrZero k)

theorem main :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ 0 < a n} ∧ Set.Infinite {n : ℕ | 1 ≤ n ∧ a n < 0} := by
  sorry

end OMA.S_oeis_a380117
