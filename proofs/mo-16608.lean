import OMAStatements.S_mo_16608

-- Proof for MathOverflow 16608: ψ(1 - x/2) = ψ(-x/2) - 2/x and Γ(1 - x) = -x Γ(-x), then algebra.

namespace OMA.P16608
open Complex OMA.S_mo_16608

end OMA.P16608

open Complex OMA.S_mo_16608 in
theorem OMA.solution : type_of% @OMA.S_mo_16608.main := by
  intro x hx
  have hx0 : x ≠ 0 := by simpa using hx 0
  -- `-x/2` is not a pole of `ψ`
  have hs : ∀ m : ℕ, -x / 2 ≠ -(m : ℂ) := by
    intro m h
    apply hx (2 * m)
    push_cast
    linear_combination (-2 : ℂ) * h
  have hψ : digamma (1 - x / 2) = digamma (-x / 2) + (-x / 2)⁻¹ := by
    rw [← digamma_apply_add_one _ hs]
    congr 1; ring
  have hG : Gamma (1 - x) = -x * Gamma (-x) := by
    rw [show 1 - x = -x + 1 by ring, Gamma_add_one _ (neg_ne_zero.2 hx0)]
  have hG0 : Gamma (-x) ≠ 0 := by
    apply Gamma_ne_zero
    intro m h
    exact hx m (by linear_combination -h)
  unfold H
  rw [show 1 - (x + 1) / 2 = 1 / 2 - x / 2 by ring, show 1 / 2 - (x + 1) / 2 = -x / 2 by ring,
    show 1 - (x + 1) = -x by ring, hψ, hG]
  field_simp
  ring
