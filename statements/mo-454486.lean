import Mathlib

/-!
# Square-free integer polynomials stay square-free modulo large primes

Source: https://mathoverflow.net/questions/454486
Credit: Sudharsan Rajendiran

The question: if `F(x_1, ..., x_n)` has integer coefficients and is square-free over `ℚ` (no repeated
polynomial factor with rational coefficients), is it true that for all sufficiently large primes `ℓ`
the reduction of `F` modulo `ℓ` has no repeated polynomial factors in `𝔽_ℓ[x_1, ..., x_n]`? We
state the affirmative answer.

Conventions: `F : MvPolynomial (Fin n) ℤ`; having no repeated factor is Mathlib's `Squarefree`
(every `d` with `d * d ∣ F` is a unit); the reductions are the coefficient maps to `ℚ` and to
`ZMod ℓ`.
-/

namespace OMA.S_mo_454486

theorem main :
    ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ),
      Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
        ∃ L : ℕ, ∀ ℓ : ℕ, ℓ.Prime → L < ℓ →
          Squarefree (MvPolynomial.map (Int.castRingHom (ZMod ℓ)) F) := by
  sorry

end OMA.S_mo_454486
