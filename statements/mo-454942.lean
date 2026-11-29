import Mathlib

/-! MathOverflow question 454942: https://mathoverflow.net/questions/454942 -/

namespace OMA.S_mo_454942

open scoped ComplexConjugate
open Polynomial

/-- The series converges throughout the open disk and has exactly S as its zeros there. -/
def IntegralZeroSet (r : ℝ) (S : Set ℂ) : Prop :=
  ∃ a : ℕ → ℤ, (∀ z : ℂ, ‖z‖ < r → Summable (fun n => (a n : ℂ) * z ^ n)) ∧
    ∀ z : ℂ, z ∈ S ↔ ‖z‖ < r ∧ HasSum (fun n => (a n : ℂ) * z ^ n) 0

/-- Conjugation invariance is necessary. A sufficient condition is that the
set be finite, consist of algebraic integers and contain every conjugate of
each of its points that lies in the disk. Conjugates outside the disk are allowed. -/
theorem main : ∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ S : Set ℂ,
    (IntegralZeroSet r S → ∀ z ∈ S, conj z ∈ S) ∧
    (S.Finite → (∀ z ∈ S, ‖z‖ < r ∧ IsIntegral ℤ z) →
      (∀ z ∈ S, ∀ w : ℂ, ‖w‖ < r → aeval w (minpoly ℤ z) = 0 → w ∈ S) →
      IntegralZeroSet r S) := by sorry

end OMA.S_mo_454942
