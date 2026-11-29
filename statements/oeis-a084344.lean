import Mathlib

/-!
# A084344: A077982(n) ≥ 5

Source: https://oeis.org/A084344
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a084344

/-- A077982 minimizes the sum of the divisor counts of the parts. -/
noncomputable def a077982 (n : ℕ) : ℕ :=
  ⨅ P : Nat.Partition n, (P.parts.map (fun k => k.divisors.card)).sum

def exceptional (n : ℕ) : Prop :=
  n = 1 ∨ n.Prime ∨ (∃ p, p.Prime ∧ n = p + 2) ∨
    (∃ p q, p.Prime ∧ q.Prime ∧ n = p * q) ∨ (∃ p, p.Prime ∧ n = p ^ 3)

theorem main :
    (∀ m : ℕ, 2 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m) →
    ∀ n : ℕ, a077982 n ≤ 5 ∧ (5 ≤ a077982 n ↔ Odd n ∧ ¬ exceptional n) := by
  sorry

end OMA.S_oeis_a084344
