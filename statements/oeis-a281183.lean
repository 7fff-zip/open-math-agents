import Mathlib

/-!
# OEIS A281183: eventual periodicity modulo k with period dividing phi(k)^2

Source: https://oeis.org/A281183
Credit: @max-otc

Claim: for every positive integer k, the sequence a(n) (offset 0) taken mod k is eventually periodic, with period dividing phi(k)^2.
Conventions: a(n) is defined through the recurrence A(n,k) from the entry (Seiichi Manyama), with a(n) = A(n,2). This is equivalent to the e.g.f. C(x)^2 (checked: a(0)=1, a(1)=2, a(2)=32).
'Eventually periodic with period dividing phi(k)^2' is stated as: there is N such that for all n ≥ N, a(n + phi(k)^2) ≡ a(n) mod k.
-/

namespace OMA.S_oeis_a281183

/-- A(n,k) with A(0,k)=1 and A(n,k) = k(k+3) A(n-1,k+6) - k(k+2) A(n-1,k+4). -/
def A : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n + 1, k => (k : ℤ) * (k + 3) * A n (k + 6) - (k : ℤ) * (k + 2) * A n (k + 4)

/-- The sequence a(n) = A(n,2), the coefficients (2n)! [x^(2n)] C(x)^2. -/
def a (n : ℕ) : ℤ := A n 2

theorem main : ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    a (n + (Nat.totient k) ^ 2) ≡ a n [ZMOD (k : ℤ)] := by
  sorry

end OMA.S_oeis_a281183
