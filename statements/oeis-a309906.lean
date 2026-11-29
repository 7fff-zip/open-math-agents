import Mathlib

/-!
# OEIS A309906: A conjectural divisor count for infinitely many primes

Sources: https://oeis.org/A309906 and https://oeis.org/A079612

The target divisor count is the number of divisors of A079612(n), multiplied
by 2 to the power of the number of divisors of n. A079612 is written using
its explicit prime factorization.
-/

namespace OMA.S_oeis_a309906

def fixedPart (n : ℕ) : ℕ :=
  if n % 2 = 1 then 2
  else
    2 ^ (n.factorization 2 + 2) *
      ((Finset.Icc 3 (n + 1)).filter (fun p => p.Prime ∧ (p - 1) ∣ n)).prod
        (fun p => p ^ (n.factorization p + 1))

def target (n : ℕ) : ℕ := (fixedPart n).divisors.card * 2 ^ n.divisors.card

theorem main :
    ∀ n : ℕ, 0 < n →
      {p : ℕ | p.Prime ∧ (p ^ n - 1).divisors.card = target n}.Infinite := by
  sorry

end OMA.S_oeis_a309906
