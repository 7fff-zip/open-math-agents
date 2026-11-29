import Mathlib

namespace OMA.S_mo_415349

/-- MathOverflow 415349, "Norm of operators similar to a unitary one"
https://mathoverflow.net/questions/415349

Question: let `U` be a unitary operator on a Hilbert space `H` and `Q ∈ B(H)` positive and
invertible. Is it true that if `‖Q U Q⁻¹‖ = 1`, then `Q` commutes with `U`?

We state the asker's claim for complex Hilbert spaces: `Q` is a unit of the algebra of bounded
operators `H →L[ℂ] H` (so `Q⁻¹` is its bounded inverse), positive in the operator sense, and
`U` lies in the unitary group of `H →L[ℂ] H`. -/
theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : H →L[ℂ] H) (Q : (H →L[ℂ] H)ˣ),
    U ∈ unitary (H →L[ℂ] H) → (Q : H →L[ℂ] H).IsPositive →
    ‖(Q : H →L[ℂ] H) * U * ((Q⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ = 1 →
    Commute (Q : H →L[ℂ] H) U := by
  sorry

end OMA.S_mo_415349
