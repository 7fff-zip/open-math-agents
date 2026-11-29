import Mathlib

/-!
# A084596: Multiplicities of prime counts between consecutive squares

Source: https://oeis.org/A084596
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a084596

def a014085 (m : ℕ) : ℕ := ((Finset.Ioo (m ^ 2) ((m + 1) ^ 2)).filter Nat.Prime).card

/-- Count over all square intervals, allowing an infinite multiplicity. -/
noncomputable def a084596 (n : ℕ) : ℕ∞ := {m | a014085 m = n}.encard

theorem main :
    (∀ m : ℕ, 0 < m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ p.Prime) ↔
    a084596 0 = 1 := by
  sorry

end OMA.S_oeis_a084596
