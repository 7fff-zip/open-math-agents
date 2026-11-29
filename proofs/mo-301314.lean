import OMAStatements.S_mo_301314
import Mathlib

open scoped BigOperators
open OMA.S_mo_301314

theorem OMA.solution : type_of% @OMA.S_mo_301314.main := by
  intro r m n U X P N C
  have hx : positivePart X - negativePart X = X := by
    ext k j
    change max (X k j) 0 - max (-X k j) 0 = X k j
    by_cases h : 0 ≤ X k j
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
  have hAbs : positivePart X + negativePart X = X.map (fun x => |x|) := by
    ext k j
    change max (X k j) 0 + max (-X k j) 0 = |X k j|
    by_cases h : 0 ≤ X k j
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
    · have hh := le_of_not_ge h
      simp [max_eq_right hh, max_eq_left (neg_nonneg.mpr hh), abs_of_nonpos hh]
  have hsub : P - N = U * X := by
    change U * positivePart X - U * negativePart X = U * X
    rw [← Matrix.mul_sub, hx]
  have hadd : P + N = U * X.map (fun x => |x|) := by
    change U * positivePart X + U * negativePart X = _
    rw [← Matrix.mul_add, hAbs]
  have hentry (i : Fin r) (j : Fin n) :
      C i j = max (P i j - N i j) 0 - P i j := by
    have hs := congrArg (fun M : Matrix (Fin r) (Fin n) ℝ => M i j) hsub
    change P i j - N i j = (U * X) i j at hs
    change max ((U * X) i j) 0 - P i j = _
    rw [hs]
  have hmin (i : Fin r) (j : Fin n) : C i j = -min (P i j) (N i j) := by
    rw [hentry]
    by_cases h : P i j ≤ N i j
    · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h]
      simp
    · have hh := le_of_not_ge h
      rw [max_eq_left (sub_nonneg.mpr hh), min_eq_right hh]
      ring
  refine ⟨?_, hmin, ?_, ?_⟩
  · constructor
    · intro h i j
      have hz : C i j = 0 := by rw [h]; rfl
      rw [hmin, neg_eq_zero] at hz
      by_cases hPN : P i j ≤ N i j
      · rw [min_eq_left hPN] at hz
        exact ⟨by rw [hz], hz ▸ hPN, Or.inl hz⟩
      · have hNP := le_of_not_ge hPN
        rw [min_eq_right hNP] at hz
        exact ⟨hz ▸ hNP, by rw [hz], Or.inr hz⟩
    · intro h
      ext i j
      change C i j = 0
      rw [hmin, neg_eq_zero]
      obtain ⟨hp, hn, h0 | h0⟩ := h i j
      · rw [h0, min_eq_left hn]
      · rw [h0, min_eq_right hp]
  · intro i j
    have hs := congrArg (fun M : Matrix (Fin r) (Fin n) ℝ => M i j) hsub
    have ha := congrArg (fun M : Matrix (Fin r) (Fin n) ℝ => M i j) hadd
    change P i j - N i j = (U * X) i j at hs
    change P i j + N i j = (U * X.map (fun x => |x|)) i j at ha
    rw [← hs, ← ha, hmin]
    by_cases h : P i j ≤ N i j
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · have hh := le_of_not_ge h
      rw [min_eq_right hh, abs_of_nonneg (sub_nonneg.mpr hh)]
      ring
  · intro A B hA hB hU hX
    have hsum (Y : Matrix (Fin m) (Fin n) ℝ) (hY : ∀ k j, |Y k j| ≤ B)
        (i : Fin r) (j : Fin n) : |(U * Y) i j| ≤ (m : ℝ) * A * B := by
      rw [Matrix.mul_apply]
      calc
        _ ≤ ∑ k : Fin m, |U i k * Y k j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin m, A * B := by
          apply Finset.sum_le_sum
          intro k _
          rw [abs_mul]
          exact mul_le_mul (hU i k) (hY k j) (abs_nonneg _) hA
        _ = _ := by simp [mul_assoc]
    have hp (i : Fin r) (j : Fin n) : |P i j| ≤ (m : ℝ) * A * B := by
      apply hsum
      intro k l
      change |max (X k l) 0| ≤ B
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_trans (le_abs_self _) (hX k l)) hB
    have hn (i : Fin r) (j : Fin n) : |N i j| ≤ (m : ℝ) * A * B := by
      apply hsum
      intro k l
      change |max (-X k l) 0| ≤ B
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_trans (neg_le_abs _) (hX k l)) hB
    have hc (i : Fin r) (j : Fin n) : |C i j| ≤ (m : ℝ) * A * B := by
      rw [hmin, abs_neg]
      by_cases h : P i j ≤ N i j
      · simpa [min_eq_left h] using hp i j
      · simpa [min_eq_right (le_of_not_ge h)] using hn i j
    calc
      _ ≤ ∑ _i : Fin r, ∑ _j : Fin n, ((m : ℝ) * A * B) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        have hh := abs_le.mp (hc i j)
        exact sq_le_sq' hh.1 hh.2
      _ = _ := by simp [mul_assoc]
