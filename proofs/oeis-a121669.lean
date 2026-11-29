import OMAStatements.S_oeis_a121669

/-! There are at most `10^n` words, while the proposed count grows like `n^n`, so the ratio tends to 0. -/

open Filter OMA.S_oeis_a121669 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a121669.main) := by
  rintro ⟨k, hk, h⟩
  refine hk.ne' (tendsto_nhds_unique h (squeeze_zero' (.of_forall fun n => by unfold proposed; positivity)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat 200)))
  filter_upwards [eventually_ge_atTop 12] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hp : (10 : ℝ) ≤ m := by exact_mod_cast (by omega : 10 ≤ m)
  have hc : count (m + 2) ≤ 10 ^ (m + 2) := by
    classical
    exact (Finset.card_filter_le _ _).trans (by simp [Word])
  have hb : (count (m + 2) : ℝ) ≤ 100 * (m : ℝ) ^ m := by
    have := pow_le_pow_left₀ (by norm_num) hp m
    have : (count (m + 2) : ℝ) ≤ 10 ^ (m + 2) := by exact_mod_cast hc
    rw [pow_add] at this
    nlinarith
  simp only [proposed, Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ m + 2), pow_nonneg (by linarith : (0 : ℝ) ≤ m) m]
