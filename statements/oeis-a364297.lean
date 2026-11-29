import Mathlib

/-!
# A364297: Mersenne primes are the odd k with a(k) = A348717(k)

Source: https://oeis.org/A364297

Credit: @max-otc

Claim: for odd k, a(k) = A348717(k) holds exactly when k is a Mersenne prime, i.e. k is prime and k = 2^m - 1 for some m.
Conventions: a has offset 0 and is A348717 applied to A163511. A163511 is defined by g 0 = 1, g 1 = 2, g (2n) = 2 * g n, and g (2n+1) = A003961 (g n) for n ≥ 1. A348717 n is the least k with A003961^[i] k = n for some i, and is 0 if there is no such k, which cannot happen for n ≥ 1.
Not stated here: the consequence about fixed points of n -> A163511(n) (A007283), which the source states as following from the conjecture.
-/

namespace OMA.S_oeis_a364297

/-- A003961: replace each prime p by the next prime, keeping exponents. -/
noncomputable def shift (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) ^ e

/-- A163511 with offset 0: g 0 = 1, g 1 = 2, g (2n) = 2 g n, g (2n+1) = A003961 (g n). -/
noncomputable def g : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | (n+2) => if (n+2) % 2 = 0 then 2 * g ((n+2)/2) else shift (g ((n+2)/2))
decreasing_by all_goals omega

/-- A348717: least k such that some iterate of A003961 applied to k equals n. -/
noncomputable def b (n : ℕ) : ℕ := sInf {k : ℕ | ∃ i : ℕ, shift^[i] k = n}

/-- A364297: a(n) = A348717(A163511(n)), offset 0. -/
noncomputable def a (n : ℕ) : ℕ := b (g n)

theorem main : ∀ k : ℕ, Odd k → (a k = b k ↔ (Nat.Prime k ∧ ∃ m : ℕ, k = 2 ^ m - 1)) := by
  sorry

end OMA.S_oeis_a364297
