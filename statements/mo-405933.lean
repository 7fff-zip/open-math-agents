import Mathlib

/-! MathOverflow 405933. At a genuine base-b position j, the digit is
the quotient by b^j reduced modulo b. The criterion uses only a
residue and also certifies a zero in the decimal power tower. -/
namespace OMA.S_mo_405933

def hasZero (b n : ℕ) : Prop :=
  ∃ j : ℕ, b ^ j ≤ n ∧ n / b ^ j % b = 0

theorem main :
    (∀ b n : ℕ, 2 ≤ b →
      (hasZero b n ↔ ∃ j : ℕ, b ^ j ≤ n ∧ n % b ^ (j + 1) < b ^ j)) ∧
    hasZero 10 (2 ^ (13579 ^ 3597)) := by sorry

end OMA.S_mo_405933
