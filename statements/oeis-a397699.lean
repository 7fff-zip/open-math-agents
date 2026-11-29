import Mathlib

/-!
# OEIS A397699: every prime appears

Source: https://oeis.org/A397699

Credit: @max-otc

Claim: for A397698(n), insert one decimal digit into n, giving m. Choose the m and prime p that maximize the exponent of p in m, breaking ties by the largest p. A397699(n) is that p. The conjecture is that every prime occurs as some A397699(n), n ≥ 1.
Conventions: offset 1. The inserted digit may go in any position, including after the last digit. The result must have exactly one more digit than n, so a leading zero is not allowed.
Not stated here: Branicky's heuristic that the conjecture is likely true, and his empirical check on primes below 10^4.
-/

namespace OMA.S_oeis_a397699

/-- Numbers obtained by inserting one decimal digit into n (no leading zero in the result). -/
def cand (n : ℕ) : Finset ℕ :=
  (((Finset.range ((Nat.digits 10 n).length + 1)) ×ˢ (Finset.range 10)).image
    (fun x => Nat.ofDigits 10
      ((Nat.digits 10 n).take x.1 ++ [x.2] ++ (Nat.digits 10 n).drop x.1))).filter
    (fun m => (Nat.digits 10 m).length = (Nat.digits 10 n).length + 1)

/-- Every prime p is the associated prime for some n ≥ 1: some m in cand n has p as a prime factor, and the pair (exponent, prime) of p in m is lexicographically maximal over all m' in cand n and primes q dividing m'. -/
theorem main : ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ ∃ m ∈ cand n, p ∈ m.primeFactors ∧
    ∀ m' ∈ cand n, ∀ q ∈ m'.primeFactors,
      m'.factorization q < m.factorization p ∨
      (m'.factorization q = m.factorization p ∧ q ≤ p) := by
  sorry

end OMA.S_oeis_a397699
