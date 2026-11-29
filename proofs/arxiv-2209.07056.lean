import OMAStatements.S_arxiv_2209_07056

open OMA.S_arxiv_2209_07056 Finset PowerSeries

private noncomputable def fac (m : ℕ) : PowerSeries ℕ :=
  (1 + X ^ m) * geom m * geom ((2 * 1 + 1) * m)

private theorem geom_zero (m : ℕ) : constantCoeff (geom m) = 1 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [geom]

private theorem fac_zero {m : ℕ} (hm : m ≠ 0) : constantCoeff (fac m) = 1 := by
  simp [fac, geom_zero, hm]

private theorem coeff_le_extend (P Q : PowerSeries ℕ) (n : ℕ) (hq : constantCoeff Q = 1) :
    coeff n P ≤ coeff n (P * Q) := by
  rw [coeff_mul]
  have hm : (n, 0) ∈ Finset.HasAntidiagonal.antidiagonal n := by simp
  have hs := single_le_sum
    (f := fun ij : ℕ × ℕ => coeff ij.1 P * coeff ij.2 Q)
    (fun _ _ => Nat.zero_le _) hm
  simpa [coeff_zero_eq_constantCoeff, hq] using hs

private theorem coeff_geom (Q : PowerSeries ℕ) (n : ℕ) :
    coeff n (geom 1 * Q) = ∑ i ∈ range (n + 1), coeff i Q := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [geom]

private theorem split_prod {n : ℕ} (hn : 1 ≤ n) :
    ∃ Q : PowerSeries ℕ, (∏ m ∈ Icc 1 n, fac m) = geom 1 * Q ∧ constantCoeff Q = 1 := by
  let S := (Icc 1 n).erase 1
  refine ⟨(1 + X) * geom 3 * ∏ m ∈ S, fac m, ?_, ?_⟩
  · rw [← mul_prod_erase (Icc 1 n) fac (mem_Icc.mpr ⟨le_rfl,hn⟩)]
    change ((1 + X ^ 1) * geom 1 * geom 3) * (∏ m ∈ S, fac m) =
      geom 1 * ((1 + X) * geom 3 * ∏ m ∈ S, fac m)
    rw [pow_one]
    ac_rfl
  · simp only [map_mul, map_add, map_one, constantCoeff_X, add_zero, geom_zero, mul_one, one_mul,
      map_prod]
    apply prod_eq_one
    intro m hm
    exact fac_zero (by have := (mem_Icc.mp (mem_of_mem_erase hm)).1; omega)

private theorem delta_mono (n : ℕ) (hn : 1 ≤ n) :
    0 < Delta 1 n ∧ Delta 1 n ≤ Delta 1 (n + 1) := by
  obtain ⟨Q,hQ,hq⟩ := split_prod hn
  change 0 < coeff n (∏ m ∈ Icc 1 n, fac m) ∧
    coeff n (∏ m ∈ Icc 1 n, fac m) ≤ coeff (n + 1) (∏ m ∈ Icc 1 (n + 1), fac m)
  have hs : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  rw [hs, prod_insert (by simp : n + 1 ∉ Icc 1 n), mul_comm (fac (n + 1)), hQ]
  constructor
  · rw [coeff_geom]
    have hl := single_le_sum (f := fun i : ℕ => coeff i Q)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.zero_lt_succ n))
    rw [coeff_zero_eq_constantCoeff, hq] at hl
    exact (by decide : 0 < 1).trans_le hl
  · refine (show coeff n (geom 1 * Q) ≤ coeff (n + 1) (geom 1 * Q) by
      rw [coeff_geom, coeff_geom]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun _ _ _ => Nat.zero_le _)).trans (coeff_le_extend _ _ _ (fac_zero (Nat.succ_ne_zero n)))

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2209_07056.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 1 (by norm_num) 1 (by norm_num)
  let n := max N 1
  have hneg := hN n (le_max_left _ _)
  obtain ⟨hd0, hd⟩ := delta_mono n (le_max_right _ _)
  have hlog : Real.log (Delta 1 n : ℝ) ≤ Real.log (Delta 1 (n + 1) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hd0) (by exact_mod_cast hd)
  simp [D] at hneg
  linarith