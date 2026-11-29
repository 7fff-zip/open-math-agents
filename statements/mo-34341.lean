import Mathlib

open Matrix

namespace OMA.S_mo_34341

noncomputable def quadratic {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ := x ⬝ᵥ (Q *ᵥ x)

-- Source https://mathoverflow.net/questions/34341.
-- A sufficient family for the nonnegative vectors specified by the author:
-- a decreasing diagonal minus the outer product of an increasing nonnegative vector.
theorem main : ∀ (n : ℕ) (d w x : Fin n → ℝ),
    Antitone d → Monotone w → (∀ i, 0 ≤ w i) → Monotone x → (∀ i, 0 ≤ x i) →
    ∀ π : Equiv.Perm (Fin n),
      quadratic (diagonal d - vecMulVec w w) x ≤
        quadratic (diagonal d - vecMulVec w w) (x ∘ π) := by sorry

end OMA.S_mo_34341
