import Mathlib

/-!
# OEIS A369967: a(n) = 1 if the arithmetic derivative of n is a multiple of 5, otherwise 0

Source: https://oeis.org/A369967
Credit: Sudharsan Rajendiran

A369967(n) is 1 if the arithmetic derivative of `n` is a multiple of 5, otherwise 0.
Antti Karttunen asks (Feb 2024) whether the asymptotic mean of this sequence is 1/5 (see also the
conjecture in A369968). We state the affirmative answer, which the question suggests: the proportion of
`n < N` whose arithmetic derivative is divisible by 5 tends to `1/5`.

Conventions: the arithmetic derivative is `n' = Sum_{p prime, p^e || n} e * n / p`, with
`0' = 1' = 0`; we write it as a sum over `n.primeFactors` with `e = n.factorization p`. The offset is 0,
and the asymptotic mean is the limit of `(1/N) * Sum_{n < N} a(n)`.
-/

namespace OMA.S_oeis_a369967

/-- The arithmetic derivative of `n` (A003415): `Sum_{p ∣ n prime} (n / p) * v_p(n)`. -/
def arithDeriv (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, (n / p) * n.factorization p

/-- A369967(n): 1 if the arithmetic derivative of `n` is a multiple of 5, otherwise 0. -/
def a (n : ℕ) : ℕ :=
  if 5 ∣ arithDeriv n then 1 else 0

theorem main :
    Filter.Tendsto (fun N : ℕ => ((∑ n ∈ Finset.range N, a n : ℕ) : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / 5)) := by
  sorry

end OMA.S_oeis_a369967
