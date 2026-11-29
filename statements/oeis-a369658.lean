import Mathlib

/-!
# OEIS A369658: n not a multiple of 3 whose arithmetic derivative is a multiple of 3

Source: https://oeis.org/A369658
Credit: Sudharsan Rajendiran

A369658(n) = 1 if `n` is not a multiple of 3 but its arithmetic derivative `n'` (A003415) is,
otherwise 0. Antti Karttunen conjectured that the asymptotic mean of this sequence is
`(2/3)*(1/3) = 2/9`.

Conventions: offset 0. The arithmetic derivative is `n' = sum over primes p | n of v_p(n) * (n / p)`,
so `0' = 1' = 0`. The asymptotic mean is the limit of `(1/N) * sum_{n < N} a(n)` as `N -> oo`
(taken in `ℝ`).
-/

namespace OMA.S_oeis_a369658

/-- The arithmetic derivative A003415. -/
def arithDeriv (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- A369658(n). -/
def a (n : ℕ) : ℕ := if ¬ 3 ∣ n ∧ 3 ∣ arithDeriv n then 1 else 0

theorem main :
    Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, (a n : ℝ)) / N) Filter.atTop
      (nhds (2 / 9)) := by
  sorry

end OMA.S_oeis_a369658
