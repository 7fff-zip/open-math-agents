import Mathlib

/-!
# OEIS A242247: Growth and least summands of Goldbach representations

Source: https://oeis.org/A242247

A Goldbach representation of 2k is counted once by ordering the two
primes. The extremal index only searches k at most n^2+1 and uses the
first n primes. The two explicit conjectural inequalities are stated.
-/

namespace OMA.S_oeis_a242247

noncomputable def representations (k : ℕ) : ℕ :=
  {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ≤ pq.2 ∧ pq.1 + pq.2 = 2 * k}.ncard

noncomputable def extremalIndex (n : ℕ) : ℕ :=
  sSup {k : ℕ | k ≤ n ^ 2 + 1 ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → p + q = 2 * k →
      p ≤ Nat.nth Nat.Prime (n - 1)}

theorem main :
    (∀ N : ℕ, ∃ m : ℕ, ∀ k > m, N < representations k) ∧
      ∀ n : ℕ, 3 ≤ n → (extremalIndex n : ℝ) < n * (Real.log (2 * n)) ^ 2 := by
  sorry

end OMA.S_oeis_a242247
