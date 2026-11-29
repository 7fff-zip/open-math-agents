import Mathlib

/-! MathOverflow 163514. With n steps remaining, the current position is one
of the previous P positions precisely for 1 ≤ n ≤ P. The observed endpoint
is excluded. All sign strings of length T have the same probability. -/
namespace OMA.S_mo_163514

def visit (P n : ℕ) (y : ℤ) : ℕ := if n ≤ P ∧ 0 < y then 1 else 0

def walk (P : ℕ) : (n : ℕ) → (Fin n → Bool) → ℤ → ℕ → ℤ × ℕ
  | 0, _, y, k => (y,k)
  | n+1, signs, y, k =>
    walk P n (Fin.tail signs) (if signs 0 then y+1 else y-1) (k+visit P (n+1) y)

def ways (P : ℕ) (finish : ℤ × ℕ → Bool) : ℕ → ℤ → ℕ → ℕ
  | 0, y, k => if finish (y,k) then 1 else 0
  | n+1, y, k =>
    let j := k+visit P (n+1) y
    ways P finish n (y-1) j + ways P finish n (y+1) j

def countPaths (T P : ℕ) (finish : ℤ × ℕ → Bool) : ℕ :=
  ∑ signs : Fin T → Bool, if finish (walk P T signs 0 0) then 1 else 0

theorem main : ∀ (T P Q : ℕ) (X : ℤ), P ≤ T → 0 < X →
    let endpoint : ℤ × ℕ → Bool := fun a => decide (a.1 = X)
    let event : ℤ × ℕ → Bool := fun a => decide (a = (X,Q))
    0 < countPaths T P endpoint →
    (countPaths T P event : ℚ) / countPaths T P endpoint =
      (ways P event T 0 0 : ℚ) / ways P endpoint T 0 0 := by sorry

end OMA.S_mo_163514
