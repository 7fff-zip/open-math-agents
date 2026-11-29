import OMAStatements.S_mo_350570
import Mathlib

namespace OMA.P_mo_350570
open Matrix OMA.S_mo_350570

lemma Q_expand {n : ℕ} (c : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm)
    (xs d : Fin n → ℝ) (t : ℝ) :
    Q c D (xs + t • d) - Q c D xs =
      t * ((c + xs ᵥ* D) ⬝ᵥ d) + t ^ 2 / 2 * (d ⬝ᵥ (D *ᵥ d)) := by
  have h1 : d ⬝ᵥ (D *ᵥ xs) = xs ⬝ᵥ (D *ᵥ d) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hD.eq]
  have h2 : xs ⬝ᵥ (D *ᵥ d) = (xs ᵥ* D) ⬝ᵥ d := Matrix.dotProduct_mulVec _ _ _
  simp only [Q, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [h1, h2]
  ring

end OMA.P_mo_350570

open Matrix OMA.S_mo_350570 in
theorem OMA.solution : type_of% @OMA.S_mo_350570.main := by
  intro m n A b c D hD xs hxs hmin x hx
  set g := c + xs ᵥ* D
  set d := x - xs
  set h := d ⬝ᵥ (D *ᵥ d)
  have key : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ (g ⬝ᵥ d) + t / 2 * h := by
    intro t ht0 ht1
    have hfeas : Feasible A b (xs + t • d) := by
      constructor
      · intro i
        have e : (A *ᵥ (xs + t • d)) i = (1 - t) * (A *ᵥ xs) i + t * (A *ᵥ x) i := by
          simp only [d, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.add_apply,
            Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring
        rw [e]
        have := hxs.1 i
        have := hx.1 i
        nlinarith
      · intro j
        have e : (xs + t • d) j = (1 - t) * xs j + t * x j := by
          simp only [d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring
        rw [e]
        have := hxs.2 j
        have := hx.2 j
        nlinarith
    have hq := hmin _ hfeas
    have e := OMA.P_mo_350570.Q_expand c D hD xs d t
    have hm : 0 ≤ t * ((g ⬝ᵥ d) + t / 2 * h) := by
      have : t * ((g ⬝ᵥ d) + t / 2 * h) = t * (g ⬝ᵥ d) + t ^ 2 / 2 * h := by ring
      rw [this]
      linarith
    exact (mul_nonneg_iff_of_pos_left ht0).mp hm
  have hgd : 0 ≤ g ⬝ᵥ d := by
    by_contra hneg
    push Not at hneg
    have hpos : 0 < (-(g ⬝ᵥ d)) / (|h| + 1) := by
      apply div_pos <;> [linarith; positivity]
    set t : ℝ := min (1 / 2) ((-(g ⬝ᵥ d)) / (|h| + 1)) with ht
    have ht0 : 0 < t := lt_min (by norm_num) hpos
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have ht2 : t ≤ (-(g ⬝ᵥ d)) / (|h| + 1) := min_le_right _ _
    have hk := key t ht0 ht1
    have habs : h ≤ |h| := le_abs_self h
    have h3 : t * (|h| + 1) ≤ -(g ⬝ᵥ d) := by
      rwa [le_div_iff₀ (by positivity)] at ht2
    nlinarith [abs_nonneg h]
  have : g ⬝ᵥ d = g ⬝ᵥ x - g ⬝ᵥ xs := by simp [d, dotProduct_sub]
  linarith
