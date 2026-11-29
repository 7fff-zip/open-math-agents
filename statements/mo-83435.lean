import Mathlib

/-!
# MathOverflow 83435: Linear independence over Q of powers of logarithms of primes

Source: https://mathoverflow.net/questions/83435
Credit: Sudharsan Rajendiran

Let `p_k` be the `k`-th prime. The asker notes that `(log p_k)_{1 ≤ k ≤ n}` is linearly independent
over `ℚ`, and asks: is it true that for all `q, n ≥ 1` the numbers `(log p_k)^q`, `1 ≤ k ≤ n`, are
linearly independent over `ℚ`? We state the affirmative answer.

Conventions: primes are indexed from `0` by `Nat.nth Nat.Prime` (so `Nat.nth Nat.Prime 0 = 2`);
linear independence of the whole family over all primes is equivalent to that of every initial
segment, i.e. to the claim for all `n`.
-/

namespace OMA.S_mo_83435

theorem main :
    ∀ q : ℕ, 1 ≤ q →
      LinearIndependent ℚ (fun k : ℕ => (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ q) := by
  sorry

end OMA.S_mo_83435
