import Mathlib

namespace OMA.S_mo_224546

def Diagonalizable {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : Prop :=
  ∃ (S : (Matrix ι ι ℝ)ˣ) (d : ι → ℝ), (S : Matrix ι ι ℝ) * M = Matrix.diagonal d * S

/-- Real diagonalizability is equivalent to feasibility of positive
definiteness and these linear equations on the blocks P, R, and Q.
Source: https://mathoverflow.net/questions/224546 -/
theorem main :
    ∀ (m n : ℕ) (a : Fin m → ℝ) (d : Fin n → ℝ) (B : Matrix (Fin m) (Fin n) ℝ),
      let D₁ := Matrix.diagonal a
      let D₂ := Matrix.diagonal d
      Diagonalizable (Matrix.fromBlocks D₁ B (-B.transpose) D₂) ↔
        ∃ (P : Matrix (Fin m) (Fin m) ℝ) (R : Matrix (Fin m) (Fin n) ℝ)
          (Q : Matrix (Fin n) (Fin n) ℝ),
          (Matrix.fromBlocks P R R.transpose Q).PosDef ∧
            P * D₁ - R * B.transpose = D₁ * P - B * R.transpose ∧
            P * B + R * D₂ = D₁ * R - B * Q ∧
            R.transpose * D₁ - Q * B.transpose = B.transpose * P + D₂ * R.transpose ∧
            R.transpose * B + Q * D₂ = B.transpose * R + D₂ * Q := by
  sorry

end OMA.S_mo_224546
