import Mathlib

/-!
# OEIS A369968: a(n) = 1 if n is not a multiple of 5, but its arithmetic derivative is, otherwise 0

Source: https://oeis.org/A369968
Credit: Sudharsan Rajendiran

A369968(n) is 1 if `n` is not a multiple of 5 but its arithmetic derivative is, otherwise 0.
Antti Karttunen conjectured (Feb 2024) that the asymptotic mean of this sequence is
`(4/5)*(1/5) = 4/25`: the proportion of `n < N` that are not multiples of 5 but whose arithmetic
derivative is divisible by 5 tends to `4/25`.

Conventions: the arithmetic derivative is `n' = Sum_{p prime, p^e || n} e * n / p`, with
`0' = 1' = 0`; we write it as a sum over `n.primeFactors` with `e = n.factorization p`. The offset is 0,
and the asymptotic mean is the limit of `(1/N) * Sum_{n < N} a(n)`.
-/

namespace OMA.S_oeis_a369968

/-- The arithmetic derivative of `n` (A003415): `Sum_{p ∣ n prime} (n / p) * v_p(n)`. -/
def arithDeriv (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, (n / p) * n.factorization p

/-- A369968(n): 1 if `n` is not a multiple of 5 but its arithmetic derivative is, otherwise 0. -/
def a (n : ℕ) : ℕ :=
  if ¬ 5 ∣ n ∧ 5 ∣ arithDeriv n then 1 else 0

theorem main :
    Filter.Tendsto (fun N : ℕ => ((∑ n ∈ Finset.range N, a n : ℕ) : ℝ) / (N : ℝ))
      Filter.atTop (nhds (4 / 25)) := by
  sorry

end OMA.S_oeis_a369968
