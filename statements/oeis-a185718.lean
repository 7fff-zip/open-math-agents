import Mathlib

/-!
# OEIS A185718: n with A_n, B_n a twin prime pair

Source: https://oeis.org/A185718
Credit: Sudharsan Rajendiran

For `n = ∏_j p_j^(k_j)` let `A_n = ∑_j p_j k_j` and `B_n = ∑_j p_j^(k_j)`. A185718 lists the `n`
for which `A_n` and `B_n` are both prime and `B_n = A_n + 2`. The entry claims that, assuming the
twin prime conjecture, there are infinitely many such `n`. We state this conditional claim exactly
as an implication: if there are infinitely many twin primes, then the set of such `n` is infinite.

Conventions: `n ≥ 1`; the sums run over `n.primeFactors` with `k_j = n.factorization p_j`; the twin
prime conjecture is that `{p | p and p + 2 are prime}` is infinite.
-/

namespace OMA.S_oeis_a185718

/-- `A_n = ∑ p k` over the prime powers `p^k` exactly dividing `n`. -/
def A (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, p * n.factorization p

/-- `B_n = ∑ p^k` over the prime powers `p^k` exactly dividing `n`. -/
def B (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, p ^ n.factorization p

theorem main :
    {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite →
      {n : ℕ | 1 ≤ n ∧ (A n).Prime ∧ (B n).Prime ∧ B n = A n + 2}.Infinite := by
  sorry

end OMA.S_oeis_a185718
