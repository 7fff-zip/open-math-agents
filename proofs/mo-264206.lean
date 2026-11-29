import OMAStatements.S_mo_264206

open Matrix OMA.S_mo_264206

private lemma one_le_condition {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {κ : ℝ} (h : HasCondition A κ) : 1 ≤ κ := by
  obtain ⟨lo, hi, hlo, hhi, rfl, h⟩ := h
  have aux {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ} (hM : HasStretch M lo hi) :
      lo ^ 2 ≤ hi ^ 2 := by
    obtain ⟨x, hx, hAx⟩ := hM.2.1
    simpa [hx, hAx] using (hM.1 x).2
  have hsq : lo ^ 2 ≤ hi ^ 2 := by
    split at h <;> exact aux h
  exact (le_div_iff₀ hlo).2 (by simpa using le_of_sq_le_sq hsq hhi)

private lemma stretch_from_energy {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℝ)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ x, normSq (A *ᵥ x) = u^2 * (x 0)^2 + v^2 * (x 1)^2) :
    HasStretch A (min u v) (max u v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have h₁ := pow_le_pow_left₀ (le_min hu hv) (min_le_left u v) 2
    have h₂ := pow_le_pow_left₀ (le_min hu hv) (min_le_right u v) 2
    have h₃ := pow_le_pow_left₀ hu (le_max_left u v) 2
    have h₄ := pow_le_pow_left₀ hv (le_max_right u v) 2
    rw [h]
    simp only [normSq, Fin.sum_univ_two]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg (x 0)),
        mul_nonneg (sub_nonneg.mpr h₂) (sq_nonneg (x 1))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h₃) (sq_nonneg (x 0)),
        mul_nonneg (sub_nonneg.mpr h₄) (sq_nonneg (x 1))]
  · by_cases huv : u ≤ v
    · exact ⟨![1,0], by norm_num [normSq, Fin.sum_univ_two],
        by norm_num [h, min_eq_left huv]⟩
    · exact ⟨![0,1], by norm_num [normSq, Fin.sum_univ_two],
        by norm_num [h, min_eq_right (le_of_not_ge huv)]⟩
  · by_cases huv : u ≤ v
    · exact ⟨![0,1], by norm_num [normSq, Fin.sum_univ_two],
        by norm_num [h, max_eq_right huv]⟩
    · exact ⟨![1,0], by norm_num [normSq, Fin.sum_univ_two],
        by norm_num [h, max_eq_left (le_of_not_ge huv)]⟩

theorem OMA.solution : type_of% @OMA.S_mo_264206.main := by
  intro a b c
  constructor
  · rintro ⟨m, n, p, A, B, hA, hB, hAB⟩
    exact ⟨one_le_condition hA, one_le_condition hB, one_le_condition hAB⟩
  · rintro ⟨ha, hb, hc⟩
    have ha₀ : 0 < a := by linarith
    have hb₀ : 0 < b := by linarith
    have hc₀ : 0 < c := by linarith
    have hia := inv_le_one_of_one_le₀ ha
    have hic := inv_le_one_of_one_le₀ hc
    let s := √(b^2 - (a⁻¹)^2)
    let t := √(1 - (c⁻¹)^2)
    have hs : s^2 = b^2 - (a⁻¹)^2 := Real.sq_sqrt <| sub_nonneg.mpr
      (pow_le_pow_left₀ (inv_nonneg.mpr ha₀.le) (hia.trans hb) 2)
    have ht : t^2 = 1 - (c⁻¹)^2 := Real.sq_sqrt <| sub_nonneg.mpr <| by
      simpa using pow_le_pow_left₀ (inv_nonneg.mpr hc₀.le) hic 2
    let A : Matrix (Fin 2) (Fin 4) ℝ := !![a, 0, 0, 0; 0, 1, 0, 0]
    let B : Matrix (Fin 4) (Fin 2) ℝ := !![a⁻¹, 0; 0, c⁻¹; s, 0; 0, t]
    have hAB : A * B = !![1, 0; 0, c⁻¹] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, B, Matrix.mul_apply, Fin.sum_univ_succ, ha₀.ne']
    refine ⟨2, 4, 2, A, B, ?_, ?_, ?_⟩
    · refine ⟨1, a, zero_lt_one, ha₀.le, (div_one _).symm, ?_⟩
      simp only [show 2 < 4 by decide, if_true]
      have h := stretch_from_energy Aᵀ a 1 ha₀.le zero_le_one (by
        intro x
        simp [A, normSq, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        ring)
      simpa only [min_eq_right ha, max_eq_left ha] using h
    · refine ⟨1, b, zero_lt_one, hb₀.le, (div_one _).symm, ?_⟩
      simp only [show ¬ 4 < 2 by decide, if_false]
      have h := stretch_from_energy B b 1 hb₀.le zero_le_one (by
        intro x
        simp [B, normSq, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_pow, hs, ht]
        ring)
      simpa only [min_eq_right hb, max_eq_left hb] using h
    · refine ⟨c⁻¹, 1, inv_pos.mpr hc₀, zero_le_one, by simp, ?_⟩
      simp only [lt_irrefl, if_false, hAB]
      have h := stretch_from_energy (!![1, 0; 0, c⁻¹]) 1 c⁻¹ zero_le_one
        (inv_nonneg.mpr hc₀.le) (by
          intro x
          simp [normSq, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
          ring)
      simpa only [min_eq_right hic, max_eq_left hic] using h
