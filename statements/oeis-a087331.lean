import Mathlib

/-!
# A087331: smallest number with all identical digits having n distinct prime divisors

Source: https://oeis.org/A087331
Credit: @max-otc

The claim is that the conjecture 'for n > 2, a(n) ≡ 0 (mod 3)' is false. The comment's witness is a(12), which is 32 twos and is ≡ 1 (mod 3).
Conventions: offset 0, and a n is the least m whose decimal digits are all equal (a repdigit with digit d in 1..9 and k ≥ 1 digits) with exactly n distinct prime divisors. It is computed with sInf on ℕ.
The statement is the negation of the conjecture: there is some n > 2 with a n % 3 ≠ 0.
-/

namespace OMA.S_oeis_a087331

/-- m is a repdigit in base 10: d repeated k times, with 1 ≤ d ≤ 9 and k ≥ 1. -/
def IsRepdigit (m : ℕ) : Prop :=
  ∃ d k : ℕ, 1 ≤ d ∧ d ≤ 9 ∧ 0 < k ∧ m = d * ((10 ^ k - 1) / 9)

/-- A087331: the smallest repdigit with exactly n distinct prime divisors. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | IsRepdigit m ∧ m.primeFactors.card = n}

theorem main : ¬ (∀ n : ℕ, 2 < n → a n % 3 = 0) := by
  sorry

end OMA.S_oeis_a087331
