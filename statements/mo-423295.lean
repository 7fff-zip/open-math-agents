import Mathlib

/-!
# Anti-Takagi: diagonalizing a Hermitian matrix by complex orthogonal congruence

Source: https://mathoverflow.net/questions/423295 (wlad, 25 May 2022).
Credit: @yhay81

The Takagi decomposition brings a complex symmetric matrix `S` to diagonal form `U S Uᵀ` with
`U Uᴴ = 1`. The question asks for the reverse analogue, an anti-Takagi decomposition: a
canonical form for a Hermitian matrix `H` under `H ↦ P H Pᴴ` with `P Pᵀ = 1` (a complex
orthogonal matrix).

Stated here is the diagonal version of that decomposition, the direct analogue of Takagi's:
every Hermitian `H` can be brought to a diagonal matrix `P H Pᴴ` by some complex `P` with
`P Pᵀ = 1`. No claim is made about other kinds of canonical forms.
-/

namespace OMA.S_mo_423295

/-- Every complex Hermitian matrix is diagonalized by a congruence `H ↦ P H Pᴴ` with a complex
orthogonal matrix `P` (`P Pᵀ = 1`). -/
theorem main :
    ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ), H.IsHermitian →
      ∃ P : Matrix (Fin n) (Fin n) ℂ, P * P.transpose = 1 ∧
        (P * H * P.conjTranspose).IsDiag := by
  sorry

end OMA.S_mo_423295
