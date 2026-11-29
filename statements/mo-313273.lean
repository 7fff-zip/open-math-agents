import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational

/-!
# Approximation of an irrational point from a given direction

Source: https://mathoverflow.net/questions/313273

The approximation rate is interpreted as a bound for arbitrarily large positive
integer denominators, with the constant independent of the denominator.
For q > 0 the error below is q times P - Q, where Q has coordinates z_i / q.
Scaling by q preserves direction. The largest universal exponent is 1, and
every positive denominator works at exponent 1 with a suitable constant.
-/
namespace OMA.S_mo_313273

def scaledError {d : ℕ} (P : Fin d → ℝ) (q : ℕ) (z : Fin d → ℤ) :
    Fin d → ℝ :=
  (q : ℝ) • P - (fun i => (z i : ℝ))

def nearDirection {d : ℕ} (D e : Fin d → ℝ) (ε : ℝ) : Prop :=
  0 < ‖D‖ ∧ ‖‖D‖⁻¹ • D - e‖ < ε

theorem main :
    (∀ (d : ℕ) (P e : Fin d → ℝ) (ε : ℝ), ‖e‖ = 1 → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q →
        ∃ z : Fin d → ℤ, nearDirection (scaledError P q z) e ε ∧
          ‖scaledError P q z‖ ≤ C) ∧
    (∃ P e : Fin 2 → ℝ, Irrational (P 0) ∧ Irrational (P 1) ∧ ‖e‖ = 1 ∧
      ∀ (a C : ℝ), 1 < a → 0 < C →
      ∃ N : ℕ, ∀ (q : ℕ) (z : Fin 2 → ℤ), N ≤ q →
        nearDirection (scaledError P q z) e (1/2) →
        C < (q : ℝ) ^ (a - 1) * ‖scaledError P q z‖) := by sorry

end OMA.S_mo_313273
