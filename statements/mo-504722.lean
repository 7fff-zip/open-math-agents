import Mathlib

/-!
# Is A378562 unbounded?

Source: https://mathoverflow.net/questions/504722
Credit: @max-otc

Claim: the number of steps a(n) to reach 1, where each step replaces n by its digit reversal
in the least base b ≥ 2 in which the reversal is smaller than n, is unbounded.
Conventions: rev b n reverses the base-b digits of n (leading zeros after reversal vanish).
a n is the least k with f^[k] n = 1. For n ≥ 2 the base n always works, so f n < n and the
trajectory reaches 1. The statement is the expected direction: a is unbounded.
-/

namespace OMA.S_mo_504722

/-- Reversal of the base-`b` digits of `n`. -/
def rev (b n : ℕ) : ℕ := Nat.ofDigits b (Nat.digits b n).reverse

/-- Least base `b ≥ 2` with `rev b n < n` (junk value 0 if none exists). -/
noncomputable def lb (n : ℕ) : ℕ := sInf {b : ℕ | 2 ≤ b ∧ rev b n < n}

/-- One step: reverse the digits of `n` in the least reducing base. -/
noncomputable def f (n : ℕ) : ℕ := rev (lb n) n

/-- Number of steps to reach 1. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | f^[k] n = 1}

theorem main : ∀ M : ℕ, ∃ n : ℕ, M < a n := by
  sorry

end OMA.S_mo_504722
