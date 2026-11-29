import Mathlib

/-!
# Odd prime divisors of p-1 as high-degree residues for p = 2n(n+1)+1

Source: https://mathoverflow.net/questions/188826
Credit: @max-otc

Question: for a prime p = 2n(n+1)+1 with n a positive integer, can every odd prime divisor q of p-1
satisfy q^n ≡ 1 (mod p)? The asker expects not (a computer search up to n = 10^7 found none).
Conventions: n = 1 (p = 5) is the trivial exception, since p-1 = 4 has no odd prime divisor,
so the statement is for n > 1. The statement is the expected answer: for every n > 1 with p prime,
some odd prime q dividing p-1 has q^n ≢ 1 (mod p).
Not stated here: the heuristic remarks and the remark about higher reciprocity laws.
-/

namespace OMA.S_mo_188826

theorem main : ∀ n : ℕ, 1 < n → (2 * n * (n + 1) + 1).Prime →
    ¬ (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 2 * n * (n + 1) →
      q ^ n ≡ 1 [MOD 2 * n * (n + 1) + 1]) := by
  sorry

end OMA.S_mo_188826
