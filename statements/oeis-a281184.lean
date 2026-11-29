import Mathlib

/-!
# OEIS A281184: periodicity of a(n) modulo k (Bala's conjecture)

Source: https://oeis.org/A281184

Credit: @max-otc

Claim: for every positive integer k, the sequence a(n) (n ≥ 0) taken modulo k is eventually
periodic with period dividing phi(k)^2.
Conventions: offset 0; a(n) = A(n,3), where A(0,k) = 1 and
A(n,k) = k(k+3) A(n-1,k+6) - k(k+2) A(n-1,k+4) (Seiichi Manyama's formula, computed in ℤ).
Eventual periodicity with period dividing phi(k)^2 is stated as: phi(k)^2 is an eventual
period, i.e. there is N with a(n + phi(k)^2) ≡ a(n) mod k for all n ≥ N. This is equivalent
because the minimal eventual period divides every eventual period.
Not stated here: the example mentioned in the OEIS comment.
-/

namespace OMA.S_oeis_a281184

/-- Auxiliary two-index array A(n,k) with A(0,k)=1 and
A(n+1,k) = k(k+3) A(n,k+6) - k(k+2) A(n,k+4). -/
def A : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n + 1, k => (k : ℤ) * (k + 3) * A n (k + 6) - (k : ℤ) * (k + 2) * A n (k + 4)

/-- OEIS A281184: a(n) = A(n,3), offset 0. -/
def a (n : ℕ) : ℤ := A n 3

theorem main : ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    a (n + (Nat.totient k) ^ 2) ≡ a n [ZMOD (k : ℤ)] := by
  sorry

end OMA.S_oeis_a281184
