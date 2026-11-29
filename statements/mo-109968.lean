import Mathlib

namespace OMA.S_mo_109968

open Polynomial

def candidate (p : ℚ[X]) (r : ℚ) : Prop :=
  if p.coeff 0 = 0 then r = 0
  else
    let q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) p
    ∃ a b : ℤ, a ∣ q.coeff 0 ∧ b ∣ q.leadingCoeff ∧ b ≠ 0 ∧ r = (a : ℚ) / b

def coefficientTest : ℕ → ℚ[X] → Prop
  | 0, p => p.natDegree = 0
  | n + 1, p => ∃ r : ℚ, candidate p r ∧ p.eval r = 0 ∧
      coefficientTest n (p /ₘ (X - C r))

theorem main : ∀ p : ℚ[X], p.Splits ↔ coefficientTest p.natDegree p := by
  sorry

end OMA.S_mo_109968
