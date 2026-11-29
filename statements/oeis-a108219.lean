import Mathlib

/-!
# OEIS A108219: Numbers n such that A001414(n) is a golden semiprime

Source: https://oeis.org/A108219
Credit: Sudharsan Rajendiran

A108219 lists the numbers `n` whose sum of prime factors with repetition (A001414) is a golden
semiprime (A108540: `p * q` with `p`, `q` prime and `|p * phi - q| < 1`, `phi` the golden ratio).
The entry considers the subsequence of `n` such that both A001414(n) and A001414(n+1) are golden
semiprimes (8, 125, 153759, 247455, ...) and conjectures that this subsequence is infinite.

Conventions: A001414(n) is `n.primeFactorsList.sum`; `phi` is `Real.goldenRatio`.
-/

namespace OMA.S_oeis_a108219

/-- Golden semiprimes (A108540): `m = p * q` with `p`, `q` prime and `|p * phi - q| < 1`. -/
def IsGoldenSemiprime (m : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q ∧ |(p : ℝ) * Real.goldenRatio - q| < 1

/-- A001414(n): the sum of the prime factors of `n` with repetition. -/
def sopfr (n : ℕ) : ℕ := n.primeFactorsList.sum

theorem main :
    Set.Infinite {n : ℕ | IsGoldenSemiprime (sopfr n) ∧ IsGoldenSemiprime (sopfr (n + 1))} := by
  sorry

end OMA.S_oeis_a108219
