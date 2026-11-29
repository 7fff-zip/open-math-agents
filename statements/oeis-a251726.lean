import Mathlib

/-!
# OEIS A251726: numbers n > 1 with gpf(n) < lpf(n)^2

Source: https://oeis.org/A251726
Credit: Sudharsan Rajendiran

A251726 lists the numbers `n > 1` for which `gpf(n) < lpf(n)^2`, where `lpf(n)` = A020639(n) and
`gpf(n)` = A006530(n) are the least and greatest prime factors of `n`. Antti Karttunen conjectured
that if `n` is in the sequence then so is `A003961(n)`, where A003961 is the prime shift: it replaces
each prime `p` in the factorization of `n` by the next larger prime (so
`A003961(∏ p^e) = ∏ nextprime(p)^e`).

Conventions: `lpf n = n.minFac`; `gpf n` is the maximum of `n.primeFactors` (as a `Finset.sup`);
`nextPrime p` is the least prime `q > p`; `A003961 n` is the product over the factorization of `n`.
Membership is `1 < n ∧ gpf n < lpf n ^ 2`.
-/

namespace OMA.S_oeis_a251726

/-- lpf(n) = A020639(n): the least prime factor of `n`. -/
def lpf (n : ℕ) : ℕ := n.minFac

/-- gpf(n) = A006530(n): the greatest prime factor of `n`. -/
def gpf (n : ℕ) : ℕ := n.primeFactors.sup id

/-- `n` is a term of A251726. -/
def InSeq (n : ℕ) : Prop := 1 < n ∧ gpf n < lpf n ^ 2

/-- The least prime greater than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q : ℕ | p < q ∧ q.Prime}

/-- A003961(n): replace each prime `p` of `n` by the next prime, keeping exponents. -/
noncomputable def A003961 (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => nextPrime p ^ e

theorem main : ∀ n : ℕ, InSeq n → InSeq (A003961 n) := by
  sorry

end OMA.S_oeis_a251726
