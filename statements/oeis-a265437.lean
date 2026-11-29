import Mathlib

/-!
# OEIS A265437 conjecture: members n > 4 have primes with maximal digit product (A137269(n) > 0)

Source: https://oeis.org/A265437
Credit: @max-otc

Claim: if n > 4 is in A265437 (n ≥ 1, A265433(n) = 0, 3 ∤ n), then A137269(n) > 0.
Conventions: A265433(n) = 0 is expressed as: no prime p with digit sum n has digit product at least that of every number with digit sum n.
A137269(n) > 0 is expressed as: some prime p with digit sum n has digit product at least that of every prime with digit sum n.
Not stated here: the remark 'due to primes with only digits 2, 3, 4' (explanatory, not a precise claim).
-/

namespace OMA.S_oeis_a265437

/-- Digit sum of m in base 10. -/
def ds (m : ℕ) : ℕ := (Nat.digits 10 m).sum

/-- Digit product of m in base 10. -/
def dp (m : ℕ) : ℕ := (Nat.digits 10 m).prod

/-- A265433(n) = 0: no prime with digit sum n attains the maximal digit product over all numbers with digit sum n. -/
def A265433Zero (n : ℕ) : Prop :=
  ¬ ∃ p : ℕ, p.Prime ∧ ds p = n ∧ ∀ m : ℕ, ds m = n → dp m ≤ dp p

/-- A137269(n) > 0: some prime with digit sum n attains the maximal digit product among primes with digit sum n. -/
def A137269Pos (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ds p = n ∧ ∀ q : ℕ, q.Prime → ds q = n → dp q ≤ dp p

theorem main : ∀ n : ℕ, 1 ≤ n → ¬ 3 ∣ n → A265433Zero n → 4 < n → A137269Pos n := by
  sorry

end OMA.S_oeis_a265437
