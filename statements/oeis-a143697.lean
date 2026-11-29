import Mathlib

/-!
# OEIS A143697: least square k^2 with n^2 - k^2 = p*q, p<q odd primes

Source: https://oeis.org/A143697
Credit: @max-otc

Claim (T. D. Noe): assuming a strong Goldbach version, namely that for every n ≥ 4 there is k with 0<k<n and n-k, n+k both prime, we get a(n) = A082467(n)^2 and p(n) = A078587(n), where p(n) = n - A082467(n) and q(n) = n + k.
Conventions: offset n ≥ 4; a, A082467 and A078587 are defined via sInf/sSup on ℕ. The hypothesis is the assumed Goldbach-type statement.
Not stated here: the q(n) = A078496(n) part (A078496 is not defined here; q = 2n - p is implied by p = n - k).
-/

namespace OMA.S_oeis_a143697

/-- A143697: least m = k^2 with k^2 + p*q = n^2, p<q odd primes. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m | ∃ k p q : ℕ, m = k ^ 2 ∧ p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p < q ∧ k ^ 2 + p * q = n ^ 2}

/-- A082467: least k>0 such that n-k and n+k are both prime (with k<n). -/
noncomputable def A082467 (n : ℕ) : ℕ :=
  sInf {k | 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime}

/-- A078587: largest prime p<n such that 2n-p is also prime. -/
noncomputable def A078587 (n : ℕ) : ℕ :=
  sSup {p | p < n ∧ p.Prime ∧ (2 * n - p).Prime}

theorem main :
    (∀ n : ℕ, 4 ≤ n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime) →
    ∀ n : ℕ, 4 ≤ n →
      a n = (A082467 n) ^ 2 ∧ A078587 n = n - A082467 n := by
  sorry

end OMA.S_oeis_a143697
