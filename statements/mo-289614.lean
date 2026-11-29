import Mathlib

/-!
# A large prime factor among `n - p_i` when none is prime

Source: https://mathoverflow.net/questions/289614
Credit: @jarrettbranch

Let `p_1, …, p_k` be the first `k` odd primes and `n` an even integer `> p_k` with `n - p_i` not
prime for all `1 ≤ i ≤ k`. *Experimental evidence suggests that there must then be at least one `i`
with `1 ≤ i ≤ k` such that `n - p_i` has a prime factor which is greater than or equal to `p_k`*;
the question asks for a proof.

Conventions:
* The `i`-th odd prime (`i = 0, 1, …`) is `Nat.nth Nat.Prime (i + 1)`.
* The one exception is `k = 1`, `n = 4`, where `n - 3 = 1` has no prime factors; `main` states the
  claim for `n ≥ 6`, which excludes it (`n - p_i = 1` forces `n = 4`).
-/

namespace OMA.S_mo_289614

/-- The `i`-th odd prime, from `i = 0`. -/
noncomputable def q (i : ℕ) : ℕ := Nat.nth Nat.Prime (i + 1)

/-- The claim of mo-289614. -/
theorem main : ∀ k n : ℕ, 1 ≤ k → Even n → 6 ≤ n → q (k - 1) < n →
    (∀ i < k, ¬ (n - q i).Prime) →
    ∃ i < k, ∃ r, r.Prime ∧ r ∣ n - q i ∧ q (k - 1) ≤ r := by
  sorry

end OMA.S_mo_289614
