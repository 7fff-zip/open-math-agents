import Mathlib

/-!
# Gilbreath's conjecture

Source: https://mathoverflow.net/questions/34669
Credit: @jarrettbranch

Starting from the primes `2, 3, 5, 7, 11, …`, repeatedly take the sequence of absolute differences
of consecutive terms. The question recalls: *Gilbreath claims that the first term in each series of
differences appears to be 1*, and asks about progress on this conjecture.

Conventions:
* `d 0 i` is the `i`-th prime (from `i = 0`); `d (k+1) i = |d k (i+1) - d k i|`.
* `main` states Gilbreath's conjecture: `d k 0 = 1` for every `k ≥ 1`.
-/

namespace OMA.S_mo_34669

/-- The `k`-th row of absolute differences of the primes. -/
noncomputable def d : ℕ → ℕ → ℕ
  | 0, i => Nat.nth Nat.Prime i
  | k + 1, i => Nat.dist (d k (i + 1)) (d k i)

/-- Gilbreath's conjecture. -/
theorem main : ∀ k : ℕ, 1 ≤ k → d k 0 = 1 := by
  sorry

end OMA.S_mo_34669
