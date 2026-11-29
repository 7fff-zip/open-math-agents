import Mathlib

/-!
# A343376: divisibility runs by a prime p

Source: https://oeis.org/A343376

Credit: @max-otc

Claim: for every prime p there exist r < s, both in A343456, with p ∣ s, such that p divides a(i) for every i with r ≤ i ≤ s.
Conventions: a has offset 0. A343456 is the set of k ≥ 1 with a(k+1) = a(k)/k, which is equivalent to k ∣ a(k).
The statement requires r < s (r = s would make the claim trivial). It does not require r and s to be consecutive in A343456, since the site's examples (r = 10, s = 32 for p = 2) are not consecutive.
Not stated here: the numerical examples for p = 2, 3, 5, 7, 11 (the conjecture covers them).
-/

namespace OMA.S_oeis_a343376

/-- A343376: a(0)=0, a(1)=1; for n ≥ 2, a(n) = a(n-1)/(n-1) if (n-1) ∣ a(n-1), else a(n-1)+a(n-2). -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (n + 2) => if (n + 1) ∣ a (n + 1) then a (n + 1) / (n + 1) else a (n + 1) + a n

/-- A343456: indices k ≥ 1 with a(k+1) = a(k)/k, i.e. k divides a(k). -/
def InA343456 (k : ℕ) : Prop := 1 ≤ k ∧ k ∣ a k

theorem main : ∀ p : ℕ, p.Prime → ∃ r s : ℕ, r < s ∧ InA343456 r ∧ InA343456 s ∧ p ∣ s ∧
    ∀ i : ℕ, r ≤ i → i ≤ s → p ∣ a i := by
  sorry

end OMA.S_oeis_a343376
