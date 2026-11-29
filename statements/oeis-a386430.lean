import Mathlib

/-!
# OEIS A386430: odd k with no 'bad' prime factor of sigma(k); conjecture on sigma(k) mod 4

Source: https://oeis.org/A386430
Credit: @max-otc

Claim: every term k of A386430 other than 1, and other than odd perfect numbers (sigma k = 2k), satisfies 4 ∣ sigma(k) (i.e. lies in A248150).
Conventions: A003961 is fully multiplicative with p ↦ next prime after p, built from the prime factorization. A term is an odd k ≥ 1 such that every prime p dividing sigma(k) and not dividing A003961(k) has equal valuation in k and in sigma(k).
Not stated here: the consequences (no common terms with A228058, no squares larger than 1) and the computational verification remark.
-/

namespace OMA.S_oeis_a386430

/-- The next prime strictly after `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q : ℕ | p < q ∧ q.Prime}

/-- A003961: fully multiplicative, sending each prime p to the next prime. -/
noncomputable def A003961 (n : ℕ) : ℕ := n.factorization.prod (fun p e => (nextPrime p) ^ e)

/-- Membership in A386430. -/
def InA386430 (k : ℕ) : Prop :=
  Odd k ∧ ∀ p : ℕ, p.Prime → p ∣ ArithmeticFunction.sigma 1 k → ¬ p ∣ A003961 k →
    k.factorization p = (ArithmeticFunction.sigma 1 k).factorization p

theorem main : ∀ k : ℕ, InA386430 k → k ≠ 1 → ArithmeticFunction.sigma 1 k ≠ 2 * k →
    4 ∣ ArithmeticFunction.sigma 1 k := by
  sorry

end OMA.S_oeis_a386430
