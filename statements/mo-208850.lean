import Mathlib

namespace OMA.S_mo_208850

open Polynomial IntermediateField

theorem main : ∀ (a : ℚ) (n : ℕ), 0 < a → 0 < n →
    Irreducible ((X : ℚ[X]) ^ n - C a) →
    ∀ (x : ℝ), 0 < x → x ^ n = (a : ℝ) →
    ∀ E : IntermediateField ℚ ℚ⟮x⟯, ∃ d : ℕ, d ∣ n ∧
      ∃ y : ℚ⟮x⟯, 0 < (y : ℝ) ∧ y ^ d = (a : ℚ⟮x⟯) ∧ E = ℚ⟮y⟯ := by
  sorry

end OMA.S_mo_208850
