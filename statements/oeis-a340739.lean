import Mathlib

/-!
# OEIS A340739: stopping times of the 3x+1 function on its range, adjusted

Source: https://oeis.org/A340739
Credit: @max-otc

Conjecture: every positive integer appears in the sequence, and each positive integer appears infinitely often.
Conventions: offset 1. f(x) = (3x+1) with all factors of 2 removed. x(n) = 6n+1 for odd n and 6n-1 for even n. a(n) is the least e ≥ 1 with f^e(x(n)) < x(n), taken as 0 if no such e exists.
Since the claim concerns values k ≥ 1, the value 0 never counts as an appearance.
Not stated here: the modular-residue observations and the numerical verification remarks.
-/

namespace OMA.S_oeis_a340739

/-- The 3x+1 function with all powers of 2 removed: f(x) = (3x+1) / 2^(v₂(3x+1)). -/
def f (x : ℕ) : ℕ := (3 * x + 1) / 2 ^ (padicValNat 2 (3 * x + 1))

/-- Starting value: 6n+1 for odd n, 6n-1 for even n. -/
def x (n : ℕ) : ℕ := if n % 2 = 1 then 6 * n + 1 else 6 * n - 1

/-- A340739: least e ≥ 1 with f^e(x n) < x n (0 if there is none). -/
noncomputable def a (n : ℕ) : ℕ := sInf {e : ℕ | 1 ≤ e ∧ f^[e] (x n) < x n}

theorem main : ∀ k : ℕ, 1 ≤ k → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = k} := by
  sorry

end OMA.S_oeis_a340739
