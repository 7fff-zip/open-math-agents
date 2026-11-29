import OMAStatements.S_mo_134017

open OMA.S_mo_134017

private theorem recurrenceStep {N ε x : ℝ} (hN : 1 ≤ N) (he : 0 < ε) (he' : ε < 1)
    (hx : 1 ≤ x) (hx' : x ≤ N) :
    let y := x - ε ^ 2 / (2 * N) * x * (x - 1) +
      ε ^ 3 / (6 * N ^ 2) * x * (x - 1) * (x - 2)
    1 ≤ y ∧ y ≤ x ∧ x - 1 ≤ 3 / ε ^ 2 * N * (Real.log x - Real.log y) := by
  let y := x - ε ^ 2 / (2 * N) * x * (x - 1) +
      ε ^ 3 / (6 * N ^ 2) * x * (x - 1) * (x - 2)
  change 1 ≤ y ∧ y ≤ x ∧ _
  have hNp : 0 < N := by linarith
  have hxp : 0 < x := by linarith
  let t := ε * (x - 2) / N
  have ht : -1 ≤ t := by
    apply (le_div_iff₀ hNp).2
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr hx)]
  have ht' : t ≤ 1 := by
    apply (div_le_iff₀ hNp).2
    nlinarith [mul_nonneg (sub_nonneg.mpr he'.le) hxp.le]
  let b := ε ^ 2 * (3 - t) / 6
  have hb : ε ^ 2 / 3 ≤ b := by
    dsimp [b]
    nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr ht')]
  have hb' : b ≤ 1 := by
    dsimp [b]
    nlinarith [mul_nonneg (sq_nonneg ε) (show 0 ≤ t + 1 by linarith),
      mul_nonneg he.le (sub_nonneg.mpr he'.le)]
  have hb0 : 0 ≤ b := le_trans (by positivity) hb
  have hbx : b * x ≤ N := le_trans (by simpa using mul_le_mul_of_nonneg_right hb' hxp.le) hx'
  have hy : y = x - b * x / N * (x - 1) := by
    dsimp [y, b, t]
    field_simp
    <;> ring
  have hy1 : 1 ≤ y := by
    rw [hy]
    nlinarith [mul_nonneg (sub_nonneg.mpr ((div_le_one hNp).2 hbx)) (sub_nonneg.mpr hx)]
  have hyx : y ≤ x := by rw [hy]; exact sub_le_self _ (by positivity)
  refine ⟨hy1, hyx, ?_⟩
  have hyp : 0 < y := by linarith
  have hl := Real.log_le_sub_one_of_pos (div_pos hyp hxp)
  rw [Real.log_div hyp.ne' hxp.ne'] at hl
  have hid : y / x = 1 - b * (x - 1) / N := by
    rw [hy]
    field_simp
    <;> ring
  rw [hid] at hl
  have hlog : b * (x - 1) ≤ (Real.log x - Real.log y) * N :=
    (div_le_iff₀ hNp).1 (by linarith)
  have hlo := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hx)
  change x - 1 ≤ 3 / ε ^ 2 * N * (Real.log x - Real.log y)
  calc
    x - 1 ≤ 3 * ((Real.log x - Real.log y) * N) / ε ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos he)).2 (by nlinarith only [hlo, hlog])
    _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_134017.main := by
  intro ε he he'
  refine ⟨3 / ε ^ 2, by positivity, ?_⟩
  intro N hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have bounds (k : ℕ) : 1 ≤ term N ε k ∧ term N ε k ≤ N := by
    induction k with
    | zero => exact ⟨hn, le_rfl⟩
    | succ k ih =>
      have h := recurrenceStep hn he he' ih.1 ih.2
      exact ⟨h.1, h.2.1.trans ih.2⟩
  let K := 3 / ε ^ 2 * (N : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have partialBound (k : ℕ) :
      ∑ j ∈ Finset.range k, (term N ε j - 1) ≤ K * (Real.log N - Real.log (term N ε k)) := by
    induction k with
    | zero => simp [term]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h : term N ε k - 1 ≤ K * (Real.log (term N ε k) - Real.log (term N ε (k+1))) :=
        (recurrenceStep hn he he' (bounds k).1 (bounds k).2).2.2
      linarith
  have totalBound (k : ℕ) : ∑ j ∈ Finset.range k, (term N ε j - 1) ≤ K * Real.log N := by
    exact (partialBound k).trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (Real.log_nonneg (bounds k).1)) hK)
  have nonneg (k : ℕ) := sub_nonneg.mpr (bounds k).1
  exact ⟨summable_of_sum_range_le nonneg totalBound, Real.tsum_le_of_sum_range_le nonneg totalBound⟩
