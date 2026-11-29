import Mathlib

/-!
# OEIS A365259: Permutation conjecture for the greedy forward-gcd sequence

Source: https://oeis.org/A365259

Positions are one-based. When assigning a term at position n, a prior
position i of at least 2 imposes a gcd condition there if i + a(i) = n.
Every finite valid prefix extends by choosing an unused common multiple
of the finitely many terms that constrain the next entry.
-/

namespace OMA.S_oeis_a365259

def Eligible (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  0 < m ∧ (∀ i, 0 < i → i < n → a i ≠ m) ∧
    1 < Nat.gcd (a (n - 1)) m ∧
    ∀ i, 2 ≤ i → i < n → i + a i = n → 1 < Nat.gcd (a i) m

theorem main :
    ∃ a : ℕ → ℕ, a 1 = 1 ∧ a 2 = 2 ∧
      (∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)) ∧
      ∀ m : ℕ, 0 < m → ∃! n, 0 < n ∧ a n = m := by
  sorry

end OMA.S_oeis_a365259
