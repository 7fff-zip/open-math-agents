import Mathlib

/-!
# OEIS A116186: Decimal expansion of real part of i^(i^i)

Source: https://oeis.org/A116186
Credit: Sudharsan Rajendiran

A116186 is the decimal expansion of `Re(i^(i^i)) = cos((π/2) e^(-π/2))`. The entry notes (citing
Marques and Sondow 2010, p. 79) that if Schanuel's conjecture is true, then `i^(i^i)` is
transcendental. We state this conditional claim: Schanuel's conjecture implies that
`i^(i^i)` (principal values, `Complex.cpow`) is transcendental over `ℚ`.

Conventions: Schanuel's conjecture is stated as: for every `n` and every `z : Fin n → ℂ` linearly
independent over `ℚ`, some `n` of the `2n` numbers `z i`, `exp (z i)` are algebraically independent
over `ℚ` (equivalently, `ℚ(z, exp z)` has transcendence degree at least `n` over `ℚ`).
-/

namespace OMA.S_oeis_a116186

/-- Schanuel's conjecture. -/
def Schanuel : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    ∃ s : Finset ℂ,
      s ⊆ Finset.univ.image z ∪ Finset.univ.image (fun i => Complex.exp (z i)) ∧
      s.card = n ∧ AlgebraicIndependent ℚ (fun x : s => (x : ℂ))

theorem main : Schanuel → Transcendental ℚ (Complex.I ^ (Complex.I ^ Complex.I)) := by
  sorry

end OMA.S_oeis_a116186
