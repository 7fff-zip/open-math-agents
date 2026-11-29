import Mathlib

/-!
# Separation of a finite grid by a real linear form

Source: https://mathoverflow.net/questions/245652
Credit: @marcusbuffett

There is a positive minimum for each fixed tuple. Ordering the grid values gives a pigeonhole upper bound. With the strict upper endpoint, every admissible tuple can be improved by rescaling, so no tuple attains a maximum.
-/

namespace OMA.S_mo_245652

def Admissible {r : ℕ} (x : Fin r → ℝ) : Prop :=
  StrictMono x ∧ (∀ i, 0 < x i ∧ x i < 1) ∧ LinearIndependent ℚ x

def value {r N : ℕ} (x : Fin r → ℝ) (a : Fin r → Fin (N+1)) : ℝ :=
  ∑ i, ((a i).val : ℝ) * x i

def Gaps {r : ℕ} (N : ℕ) (x : Fin r → ℝ) : Set ℝ :=
  {d | ∃ a b : Fin r → Fin (N+1), a ≠ b ∧ |value x a - value x b| = d}

theorem main :
    ∀ (r N : ℕ), 5 ≤ r → 5 ≤ N → ∀ x : Fin r → ℝ, Admissible x →
      ∃ δ : ℝ, 0 < δ ∧ IsLeast (Gaps N x) δ ∧
        (((N+1)^r - 1 : ℕ) : ℝ) * δ ≤ N * ∑ i, x i ∧
        ∃ y : Fin r → ℝ, Admissible y ∧ ∃ ε : ℝ, IsLeast (Gaps N y) ε ∧ δ < ε := by sorry

end OMA.S_mo_245652
