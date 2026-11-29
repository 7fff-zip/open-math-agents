import Mathlib

/-!
# Reduction modulo primes of polynomials with a root on the unit circle
Source: https://mathoverflow.net/questions/182669

The coefficient symmetry uses the original degree, even when the leading
coefficient vanishes after reduction.
-/

namespace OMA.S_mo_182669

theorem main : ∀ p : Polynomial ℤ, Irreducible p →
    (∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0) →
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ ℓ : ℕ, ℓ.Prime → ∀ i ≤ p.natDegree,
        (p.map (Int.castRingHom (ZMod ℓ))).coeff (p.natDegree - i) =
          (ε : ZMod ℓ) * (p.map (Int.castRingHom (ZMod ℓ))).coeff i := by sorry

end OMA.S_mo_182669
