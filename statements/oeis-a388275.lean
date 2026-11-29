import Mathlib

/-!
# OEIS A388275: k and sigma(k) share the largest prime factor with equal exponent

Source: https://oeis.org/A388275
Credit: Sudharsan Rajendiran

A388275 lists the numbers `k` such that `k` and `sigma(k)` have the same largest prime factor and
that prime has the same exponent in both, with `a(1) = 1` included by convention; equivalently
(PARI program) `A053585(sigma(k)) = A053585(k)`, where A053585(n) is the largest prime factor of `n`
raised to its exponent in `n` (and A053585(1) = 1). The entry (Antti Karttunen) asks whether 1 is the
only common term of this sequence and A001694 (the powerful numbers). We state the affirmative answer:
every powerful `k ≥ 1` in the sequence equals 1.

Conventions: `P n = n.primeFactors.sup id` is the largest prime factor (0 for `n = 1`), and
`lpp n = P n ^ n.factorization (P n)`, so `lpp 1 = 1`. Powerful: every prime divisor `p` of `k` has
`p^2 ∣ k` (this includes `k = 1`).
-/

namespace OMA.S_oeis_a388275

/-- The largest prime factor of `n` (0 if `n ≤ 1`). -/
def P (n : ℕ) : ℕ := n.primeFactors.sup id

/-- A053585(n): the largest prime factor of `n` to the power of its exponent in `n`. -/
def lpp (n : ℕ) : ℕ := P n ^ n.factorization (P n)

/-- Membership in A388275. -/
def InSeq (k : ℕ) : Prop := 1 ≤ k ∧ lpp (ArithmeticFunction.sigma 1 k) = lpp k

/-- Membership in A001694 (powerful numbers). -/
def Powerful (k : ℕ) : Prop := 1 ≤ k ∧ ∀ p : ℕ, p.Prime → p ∣ k → p ^ 2 ∣ k

/-- Question of A388275, stated affirmatively: 1 is the only powerful term. -/
theorem main : ∀ k : ℕ, InSeq k → Powerful k → k = 1 := by
  sorry

end OMA.S_oeis_a388275
