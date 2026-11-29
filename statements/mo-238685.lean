import Mathlib

/-!
# GCD in polynomial vs. formal power series rings

Source: https://mathoverflow.net/questions/238685
Credit: @Aryan-Poonacha

Use the divisibility characterization of a greatest common divisor. This
allows every choice of its unit factor, as in the source's clarification.
-/

namespace OMA.S_mo_238685

theorem main : ∀ (n : ℕ) (f g h : MvPolynomial (Fin n) ℂ),
    (∀ p, p ∣ h ↔ p ∣ f ∧ p ∣ g) →
    ∀ q : MvPowerSeries (Fin n) ℂ,
      q ∣ (h : MvPowerSeries (Fin n) ℂ) ↔
        q ∣ (f : MvPowerSeries (Fin n) ℂ) ∧ q ∣ (g : MvPowerSeries (Fin n) ℂ) := by
  sorry

end OMA.S_mo_238685
