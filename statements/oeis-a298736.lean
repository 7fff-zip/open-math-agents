import Mathlib

/-!
# OEIS A298736: a(n) >= 0 for all n >= 1 is equivalent to Goldbach's conjecture

Source: https://oeis.org/A298736
Credit: @max-otc

The claim: 'a(n) >= 0 for n >= 1' is equivalent to Goldbach's conjecture
(every even number > 2 is a sum of two primes).
Conventions: offset 1, prime(n) = Nat.nth Nat.Prime (n-1); s(n) is the least even x > prime(n)
such that x - p is composite (greater than 1 and not prime) for every prime p <= prime(n).
Goldbach is stated as: for every m >= 2, 2*m is a sum of two primes.
-/

namespace OMA.S_oeis_a298736

/-- The n-th prime, with prime 1 = 2. -/
noncomputable def pr (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- s(n): smallest even x > prime(n) with x - p composite for all primes p ≤ prime(n). -/
noncomputable def s (n : ℕ) : ℕ :=
  sInf {x : ℕ | Even x ∧ pr n < x ∧ ∀ p : ℕ, p.Prime → p ≤ pr n → (1 < x - p ∧ ¬ (x - p).Prime)}

/-- a(n) = s(n) - prime(n+1) + 3. -/
noncomputable def a (n : ℕ) : ℤ := (s n : ℤ) - (pr (n + 1) : ℤ) + 3

/-- Goldbach's conjecture. -/
def Goldbach : Prop := ∀ m : ℕ, 2 ≤ m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * m = p + q

theorem main : (∀ n : ℕ, 1 ≤ n → 0 ≤ a n) ↔ Goldbach := by
  sorry

end OMA.S_oeis_a298736
