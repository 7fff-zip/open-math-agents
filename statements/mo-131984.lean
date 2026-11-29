import Mathlib

/-! MathOverflow 131984. The advertised expectation need not even be
defined: the inverse in the trace may fail to exist with positive probability.
A fair coin suffices, with the two diagonal outcomes D₀ and D₁. -/
namespace OMA.S_mo_131984

theorem main :
    ∀ N K : ℕ, 0 < K → K < N →
    ∀ A : Matrix (Fin N) (Fin K) ℂ, LinearIndependent ℂ A.col →
    ∀ b : ℝ, 0 < b →
    ∃ d₀ d₁ : Fin N → ℂ,
      (1 / 2 : ℂ) • (Matrix.diagonal d₀ + Matrix.diagonal d₁) =
        (b : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) ∧
      (A.conjTranspose * Matrix.diagonal d₀ * A).det = 0 := by sorry

end OMA.S_mo_131984
