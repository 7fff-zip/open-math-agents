import Mathlib

/-!
# OEIS A179481: Record positions of the odd-part difference periods give primes

Source: https://oeis.org/A179481
Credit: Sudharsan Rajendiran

For odd `m > k > 0` write `m <-> k` for the odd part A000265(m - k). The sequence
`m <-> k, m <-> (m <-> k), ...` is periodic, and A179480(n) (offset 2) is its smallest period for
`m = 2n - 1`, `k = 1`. A179481(n) = `2 t(n) - 1` where `t(n)` runs through the record positions of
A179480. The entry asks whether every term of A179481 is prime; Gary W. Adamson (Sep 04 2012)
conjectures that all terms are primes. We state this answer: if `n ≥ 2` is a record position of
A179480 (its value exceeds all earlier values), then `2n - 1` is prime.

Conventions: with `f(x) = oddPart(2n - 1 - x)`, the iterates of `f` starting from `1` are `1`,
`m <-> 1`, `m <-> (m <-> 1)`, ...; the period is the least `p > 0` with `f^[p] 1 = 1`. The odd part
of `x` is `x / 2^(v_2(x))`. The definitions reproduce the listed data of A179480 and A179481
(checked numerically).
-/

namespace OMA.S_oeis_a179481

/-- The odd part of `x` (A000265). -/
def oddPart (x : ℕ) : ℕ := x / 2 ^ x.factorization 2

/-- The map `x ↦ (2n - 1) <-> x`. -/
def f (n x : ℕ) : ℕ := oddPart (2 * n - 1 - x)

/-- A179480(n): the smallest period of `1, f 1, f (f 1), ...` for `m = 2n - 1`. -/
noncomputable def per (n : ℕ) : ℕ := sInf {p : ℕ | 0 < p ∧ (f n)^[p] 1 = 1}

theorem main : ∀ n : ℕ, 2 ≤ n → (∀ j : ℕ, 2 ≤ j → j < n → per j < per n) →
    (2 * n - 1).Prime := by
  sorry

end OMA.S_oeis_a179481
