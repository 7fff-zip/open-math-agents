import Mathlib

open scoped Matrix MatrixOrder

namespace OMA.S_mo_190676

/-- A family of strictly positive definite `d × d` real matrices `Λ₁, …, Λₙ` satisfies the
    operator arithmetic-harmonic mean inequality if for all strictly positive definite
    `X₁, …, Xₙ`,
    `tr[(∑ᵢ Λᵢ^{1/2} Xᵢ⁻¹ Λᵢ^{1/2})⁻¹] ≤ tr(∑ᵢ Λᵢ Xᵢ)`. -/
noncomputable def SatisfiesAHM {n d : ℕ} (Λ : Fin n → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ X : Fin n → Matrix (Fin d) (Fin d) ℝ,
    (∀ i, (X i).PosDef) →
    (∑ i, CFC.sqrt (Λ i) * (X i)⁻¹ * CFC.sqrt (Λ i))⁻¹.trace ≤
      (∑ i, Λ i * X i).trace

/-- Necessary and sufficient characterization of the operator arithmetic-harmonic mean
    inequality with strictly positive definite operator weights `Λ₁, …, Λₙ`, together
    with the sufficiency and non-necessity of `∑ᵢ Λᵢ ≥ I` (MathOverflow #190676):
    1. `SatisfiesAHM Λ` holds if and only if there exist matrices `Q₁, …, Qₙ` with
       `Qᵢ Qᵢᵀ ≤ I` (contractions) such that `∑ᵢ Λᵢ Qᵢ = I`.
    2. In particular, `I ≤ ∑ᵢ Λᵢ` is sufficient for `SatisfiesAHM Λ`.
    3. However, `I ≤ ∑ᵢ Λᵢ` is not necessary (even for `n = 2, d = 2`). -/
theorem main :
    (∀ {n d : ℕ}, 0 < n → ∀ (Λ : Fin n → Matrix (Fin d) (Fin d) ℝ),
      (∀ i, (Λ i).PosDef) →
      (SatisfiesAHM Λ ↔
        ∃ Q : Fin n → Matrix (Fin d) (Fin d) ℝ,
          (∑ i, Λ i * Q i = 1) ∧ ∀ i, Q i * (Q i)ᵀ ≤ 1)) ∧
    (∀ {n d : ℕ}, 0 < n → ∀ (Λ : Fin n → Matrix (Fin d) (Fin d) ℝ),
      (∀ i, (Λ i).PosDef) → (1 ≤ ∑ i, Λ i) → SatisfiesAHM Λ) ∧
    (∃ Λ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i, (Λ i).PosDef) ∧ SatisfiesAHM Λ ∧ ¬ (1 ≤ ∑ i, Λ i)) := by
  sorry

end OMA.S_mo_190676
