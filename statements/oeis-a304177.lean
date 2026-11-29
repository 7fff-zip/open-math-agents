import Mathlib

/-!
# OEIS A304177: initial values for Inkeri's primality test for Fermat numbers

Source: https://oeis.org/A304177

Credit: @max-otc

Claim: every term of the union of the sequences b (b(1)=8, b(2)=488, b(n)=62*b(n-1)-b(n-2)) and c (c(1)=22, c(2)=10582, c(n)=482*c(n-1)-c(n-2)) works as the initial value v_0 of Inkeri's test. That is, for every m ≥ 2, F_m = 2^(2^m)+1 is prime iff F_m divides v_(2^m-2), where v_i = v_(i-1)^2 - 2.
Conventions: the Lean index n starts at 0 and stands for the OEIS index n+1, so bSeq 0 = b(1) and cSeq 0 = c(1). The sequences are over ℤ. The union is expressed as the conjunction of the claim for b and for c.
Reading of 'can be used as an initial value': the iff holds for all m ≥ 2.
-/

namespace OMA.S_oeis_a304177

/-- The sequence b shifted by one: bSeq n = b(n+1), with b(1)=8, b(2)=488, b(n)=62*b(n-1)-b(n-2). -/
def bSeq : ℕ → ℤ
  | 0 => 8
  | 1 => 488
  | (n + 2) => 62 * bSeq (n + 1) - bSeq n

/-- The sequence c shifted by one: cSeq n = c(n+1), with c(1)=22, c(2)=10582, c(n)=482*c(n-1)-c(n-2). -/
def cSeq : ℕ → ℤ
  | 0 => 22
  | 1 => 10582
  | (n + 2) => 482 * cSeq (n + 1) - cSeq n

/-- The series v_0 = x, v_(i+1) = v_i^2 - 2. -/
def vSeq (x : ℤ) : ℕ → ℤ
  | 0 => x
  | (i + 1) => (vSeq x i) ^ 2 - 2

/-- Inkeri's test with initial value x is correct for all Fermat numbers F_m, m ≥ 2. -/
def InkeriOK (x : ℤ) : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (Nat.Prime (2 ^ 2 ^ m + 1) ↔ ((2 ^ 2 ^ m + 1 : ℤ) ∣ vSeq x (2 ^ m - 2)))

theorem main : ∀ n : ℕ, InkeriOK (bSeq n) ∧ InkeriOK (cSeq n) := by
  sorry

end OMA.S_oeis_a304177
