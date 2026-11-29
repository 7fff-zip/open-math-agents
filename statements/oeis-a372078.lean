import Mathlib

/-!
# OEIS A372078: primes p introduced in A373390 by 3*p

Source: https://oeis.org/A372078
Credit: @max-otc

Claim (conjecture): the primes p such that the first term of A373390 divisible by p is 3*p are exactly 5, 13, 17, 29, 41, 43, 47, 59, 67, 97, 157, and there are no others.
Conventions: A373390 has offset 1, with a(1..3) = 1, 2, 3, and a(n) is the smallest unused positive number coprime to a(n-1) sharing a factor with some a(k), k ≤ n-2. 'Introduced by 3*p' is read as: 3*p is the first term divisible by p.
Not stated here: the equivalent comment that for every prime p after the 37th prime, the terms 2*p, x, p appear consecutively (x as in A373790).
-/

namespace OMA.S_oeis_a372078

/-- Next term of A373390, given the list of previous terms with the newest first. -/
noncomputable def next : List ℕ → ℕ
  | [] => 0
  | prev :: rest => sInf {m : ℕ | 0 < m ∧ m ∉ (prev :: rest) ∧ Nat.Coprime m prev ∧
      ∃ x ∈ rest, ¬ Nat.Coprime m x}

/-- Terms list, newest first, after `k` steps from the initial terms 1, 2, 3. -/
noncomputable def L : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (L k) :: L k

/-- A373390 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (L n).reverse.getD (n - 1) 0

/-- The conjecture: the primes introduced by 3*p are exactly the eleven listed. -/
theorem main : {p : ℕ | p.Prime ∧ ∃ n, 1 ≤ n ∧ a n = 3 * p ∧ ∀ m, 1 ≤ m → m < n → ¬ p ∣ a m} =
    ((({5, 13, 17, 29, 41, 43, 47, 59, 67, 97, 157} : Finset ℕ)) : Set ℕ) := by
  sorry

end OMA.S_oeis_a372078
