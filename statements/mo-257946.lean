import Mathlib

/-!
# Variability of a finite Fourier coefficient with the modulus

Source: https://mathoverflow.net/questions/257946

The upper bound on the new modulus gives an explicit sufficient
multiplicative enlargement by dividing it by the original modulus.
The coefficient is written as in the displayed sum in the question.
-/

open scoped BigOperators

namespace OMA.S_mo_257946

noncomputable def coefficient (m : ℤ) (g s modulus : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 s, Complex.exp
    (((2 * Real.pi * ((m : ℝ) * (2 : ℝ) ^ g * k / modulus) : ℝ) : ℂ) * Complex.I)

theorem main : ∀ (m : ℤ) (g s modulus : ℕ), 0 < s → Odd modulus →
    ∃ modulus' : ℕ, Odd modulus' ∧
      modulus ≤ modulus' ∧ modulus' ≤ max modulus (6 * (m.natAbs + 1) * 2 ^ g * s + 1) ∧
      (s : ℝ) / 2 < ‖coefficient m g s modulus'‖ := by sorry

end OMA.S_mo_257946
