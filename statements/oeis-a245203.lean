import Mathlib

/-!
# OEIS A245203: 4n+3 as the mean of two primes of the form 4m+3

Source: https://oeis.org/A245203
Credit: Sudharsan Rajendiran

A245203(n) (offset 0) is the least `k ≥ 0` such that A004767(n) = 4n+3 is the mean of the primes
4(n-k)+3 and 4(n+k)+3, or -1 if no such `k` exists. The entry records the conjecture (SeqFan post by
Mike T.W., Jul 10 2014) that 4n+3 is either prime or the mean of two primes in A004767, i.e. that
A245203 never takes the value -1. We state: for every `n ≥ 0` there is `k` with `0 ≤ k ≤ n` such
that both 4(n-k)+3 and 4(n+k)+3 are prime (the case `k = 0` is 4n+3 prime).

Conventions: `k ≤ n` keeps 4(n-k)+3 a member of A004767 (numbers of the form 4m+3 with `m ≥ 0`),
so natural-number subtraction is exact.
-/

namespace OMA.S_oeis_a245203

theorem main : ∀ n : ℕ, ∃ k : ℕ, k ≤ n ∧ (4 * (n - k) + 3).Prime ∧ (4 * (n + k) + 3).Prime := by
  sorry

end OMA.S_oeis_a245203
