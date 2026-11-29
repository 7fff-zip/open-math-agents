import OMAStatements.S_mo_150906
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_150906.main := by
  refine ⟨1, by norm_num, fun N G _ => ?_⟩
  have hcard : ∀ σ : Equiv.Perm (Fin N), OMA.S_mo_150906.localMaximaCard G σ ≤ N := by
    intro σ
    unfold OMA.S_mo_150906.localMaximaCard OMA.S_mo_150906.localMaximaValues
    exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have hsum :
      ∑ σ : Equiv.Perm (Fin N), (OMA.S_mo_150906.localMaximaCard G σ : ℝ) ≤
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * (N : ℝ) := by
    calc
      ∑ σ : Equiv.Perm (Fin N), (OMA.S_mo_150906.localMaximaCard G σ : ℝ)
        ≤ ∑ _σ : Equiv.Perm (Fin N), (N : ℝ) :=
          Finset.sum_le_sum (fun σ _ => Nat.cast_le.mpr (hcard σ))
      _ = (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [OMA.S_mo_150906.expectedLocalMaxima,
    div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩))]
  calc
    ∑ σ : Equiv.Perm (Fin N), (OMA.S_mo_150906.localMaximaCard G σ : ℝ)
      ≤ (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * (N : ℝ) := hsum
    _ = 1 * (N : ℝ) * (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by ring
