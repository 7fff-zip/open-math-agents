import Mathlib

/-!
# A065306: The Goldbach permutation

Source: https://oeis.org/A065306
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a065306

/-- A065305 orders pairs of odd primes by increasing larger prime, then by increasing
smaller prime. For q ≤ p, Nat.pair p q = p² + p + q, which preserves this order. -/
def valid (k : ℕ) : Prop :=
  let (p, q) := Nat.unpair k
  p.Prime ∧ q.Prime ∧ 2 < q ∧ q ≤ p

/-- Zero-based encoding of the positive value (p + q)/2 - 2. -/
def value (k : ℕ) : ℕ := ((Nat.unpair k).1 + (Nat.unpair k).2) / 2 - 3

def firstOccurrence (k : ℕ) : Prop :=
  valid k ∧ ∀ j < k, valid j → value j ≠ value k

noncomputable def a065306 (n : ℕ+) : ℕ+ :=
  Equiv.pnatEquivNat.symm (value (Nat.nth firstOccurrence (Equiv.pnatEquivNat n)))

/-- A065307 gives the position in A065306. At an attained value the position is unique. -/
noncomputable def a065307 : ℕ+ → ℕ+ := Function.invFun a065306

theorem main :
    (∀ m : ℕ, 2 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m) →
    Function.Bijective a065306 ∧ Function.LeftInverse a065307 a065306 ∧
      Function.RightInverse a065307 a065306 := by
  sorry

end OMA.S_oeis_a065306
