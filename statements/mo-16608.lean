import Mathlib

/-!
# Hadamard's Gamma function: the functional equation

Source: https://mathoverflow.net/questions/16608

Question (MathOverflow 16608). The asker wants a derivation of the basic properties of Hadamard's
Gamma function, for instance that it satisfies `H(x+1) = x H(x) + 1/Γ(1-x)`.

`main` states that functional equation for Hadamard's Gamma function in its standard closed form
(the one quoted in the MO answer)
`H(x) = (ψ(1 - x/2) - ψ(1/2 - x/2)) / (2 Γ(1 - x))`, with `ψ` the digamma function.

Translation choices:
* `x` is complex, `Γ = Complex.Gamma`, `ψ = Complex.digamma` (the logarithmic derivative of `Γ`).
* The closed form is a quotient whose factors have poles exactly at the non-negative integers
  (`H` itself extends to an entire function), so the identity is stated for `x ∉ {0, 1, 2, …}`,
  where every term of the closed form is a genuine (finite) value.
-/

namespace OMA.S_mo_16608

open Complex

/-- Hadamard's Gamma function, `H(x) = (ψ(1 - x/2) - ψ(1/2 - x/2)) / (2 Γ(1 - x))`. -/
noncomputable def H (x : ℂ) : ℂ :=
  (digamma (1 - x / 2) - digamma (1 / 2 - x / 2)) / (2 * Gamma (1 - x))

/-- The functional equation `H(x+1) = x H(x) + 1/Γ(1-x)`. -/
theorem main : ∀ x : ℂ, (∀ n : ℕ, x ≠ n) →
    H (x + 1) = x * H x + (Gamma (1 - x))⁻¹ := by
  sorry

end OMA.S_mo_16608
