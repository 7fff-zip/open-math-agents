import OMAStatements.S_oeis_a266616
import Mathlib

open OMA.S_oeis_a266616 PowerSeries

theorem OMA.a266616_rule : ∀ l c r : Bool,
    ruleOut 41 l c r = ((l && !c && r) || (!l && c && r) || (!l && !c && !r)) := by decide

/-- Rule 41 has period four: one ON cell at `t`; all ON except `t-2..t`; ON cells `t-2`, `t`;
all ON except `t-4`, `t-3`, `t-1`, `t`. -/
theorem OMA.a266616_pat (t : ℕ) : ∀ i : ℤ, cell 41 t i =
    decide ((t % 4 = 0 ∧ i = (t : ℤ)) ∨ (t % 4 = 1 ∧ ¬ ((t : ℤ) - 2 ≤ i ∧ i ≤ (t : ℤ))) ∨
      (t % 4 = 2 ∧ (i = (t : ℤ) - 2 ∨ i = (t : ℤ))) ∨
      (t % 4 = 3 ∧ ¬ (i = (t : ℤ) - 4 ∨ i = (t : ℤ) - 3 ∨ i = (t : ℤ) - 1 ∨ i = (t : ℤ)))) := by
  induction t with
  | zero =>
    intro i
    show decide (i = 0) = _
    rw [Bool.eq_iff_iff]
    push_cast
    simp only [decide_eq_true_eq, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false]
  | succ t ih =>
    intro i
    show ruleOut 41 (cell 41 t (i - 1)) (cell 41 t i) (cell 41 t (i + 1)) = _
    rw [OMA.a266616_rule, ih, ih, ih, Bool.eq_iff_iff]
    have h4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases h4 with ht | ht | ht | ht
    · have ht' : (t + 1) % 4 = 1 := by omega
      simp only [ht, ht', Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, not_not, true_and, and_true, false_and, and_false, true_or,
        or_true, false_or, or_false]
      push_cast
      try simp only [true_and, and_true, false_and, and_false, true_or, or_true, false_or,
        or_false, not_true_eq_false, not_false_eq_true]
      omega
    · have ht' : (t + 1) % 4 = 2 := by omega
      simp only [ht, ht', Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, not_not, true_and, and_true, false_and, and_false, true_or,
        or_true, false_or, or_false]
      push_cast
      try simp only [true_and, and_true, false_and, and_false, true_or, or_true, false_or,
        or_false, not_true_eq_false, not_false_eq_true]
      omega
    · have ht' : (t + 1) % 4 = 3 := by omega
      simp only [ht, ht', Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, not_not, true_and, and_true, false_and, and_false, true_or,
        or_true, false_or, or_false]
      push_cast
      try simp only [true_and, and_true, false_and, and_false, true_or, or_true, false_or,
        or_false, not_true_eq_false, not_false_eq_true]
      omega
    · have ht' : (t + 1) % 4 = 0 := by omega
      simp only [ht, ht', Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, not_not, true_and, and_true, false_and, and_false, true_or,
        or_true, false_or, or_false]
      push_cast
      try simp only [true_and, and_true, false_and, and_false, true_or, or_true, false_or,
        or_false, not_true_eq_false, not_false_eq_true]
      omega

theorem OMA.a266616_cnt (t : ℕ) : (onCount 41 t : ℤ) =
    ∑ j ∈ Finset.range (2 * t + 1), if cell 41 t ((j : ℤ) - t) then (1 : ℤ) else 0 := by
  unfold onCount
  push_cast
  rfl

theorem OMA.a266616_r0 (t : ℕ) (ht : t % 4 = 0) : (onCount 41 t : ℤ) = 1 := by
  rw [OMA.a266616_cnt]
  have h : ∀ j ∈ Finset.range (2 * t + 1),
      (if cell 41 t ((j : ℤ) - (t : ℤ)) then (1 : ℤ) else 0) =
        (if j = 2 * t then (1 : ℤ) else 0) := by
    intro j _
    rw [OMA.a266616_pat]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  split_ifs <;> omega

theorem OMA.a266616_r1 (t : ℕ) (ht : t % 4 = 1) : (onCount 41 t : ℤ) = 2 * (t : ℤ) - 2 := by
  rw [OMA.a266616_cnt]
  have h : ∀ j ∈ Finset.range (2 * t + 1),
      (if cell 41 t ((j : ℤ) - (t : ℤ)) then (1 : ℤ) else 0) =
        1 - ((if j = 2 * t - 2 then (1 : ℤ) else 0) + (if j = 2 * t - 1 then (1 : ℤ) else 0)
          + (if j = 2 * t then (1 : ℤ) else 0)) := by
    intro j _
    rw [OMA.a266616_pat]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  split_ifs <;> omega

theorem OMA.a266616_r2 (t : ℕ) (ht : t % 4 = 2) : (onCount 41 t : ℤ) = 2 := by
  rw [OMA.a266616_cnt]
  have h : ∀ j ∈ Finset.range (2 * t + 1),
      (if cell 41 t ((j : ℤ) - (t : ℤ)) then (1 : ℤ) else 0) =
        (if j = 2 * t - 2 then (1 : ℤ) else 0) + (if j = 2 * t then (1 : ℤ) else 0) := by
    intro j _
    rw [OMA.a266616_pat]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs <;> omega

theorem OMA.a266616_r3 (t : ℕ) (ht : t % 4 = 3) : (onCount 41 t : ℤ) = 2 * (t : ℤ) - 3 := by
  rw [OMA.a266616_cnt]
  have h : ∀ j ∈ Finset.range (2 * t + 1),
      (if cell 41 t ((j : ℤ) - (t : ℤ)) then (1 : ℤ) else 0) =
        1 - ((if j = 2 * t - 4 then (1 : ℤ) else 0) + (if j = 2 * t - 3 then (1 : ℤ) else 0)
          + (if j = 2 * t - 1 then (1 : ℤ) else 0) + (if j = 2 * t then (1 : ℤ) else 0)) := by
    intro j _
    rw [OMA.a266616_pat]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  split_ifs <;> omega

/-- The row counts satisfy `c(n) = c(n-2) + c(n-4) - c(n-6)`. -/
theorem OMA.a266616_crec (m : ℕ) : (onCount 41 (m + 6) : ℤ) =
    onCount 41 (m + 4) + onCount 41 (m + 2) - onCount 41 m := by
  have h4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h4 with hm | hm | hm | hm
  · rw [OMA.a266616_r2 (m + 6) (by omega), OMA.a266616_r0 (m + 4) (by omega),
      OMA.a266616_r2 (m + 2) (by omega), OMA.a266616_r0 m hm]
    norm_num
  · rw [OMA.a266616_r3 (m + 6) (by omega), OMA.a266616_r1 (m + 4) (by omega),
      OMA.a266616_r3 (m + 2) (by omega), OMA.a266616_r1 m hm]
    push_cast
    ring
  · rw [OMA.a266616_r0 (m + 6) (by omega), OMA.a266616_r2 (m + 4) (by omega),
      OMA.a266616_r0 (m + 2) (by omega), OMA.a266616_r2 m hm]
    norm_num
  · rw [OMA.a266616_r1 (m + 6) (by omega), OMA.a266616_r3 (m + 4) (by omega),
      OMA.a266616_r1 (m + 2) (by omega), OMA.a266616_r3 m hm]
    push_cast
    ring

theorem OMA.a266616_cvals : (onCount 41 0 : ℤ) = 1 ∧ (onCount 41 1 : ℤ) = 0 ∧
    (onCount 41 2 : ℤ) = 2 ∧ (onCount 41 3 : ℤ) = 3 ∧ (onCount 41 4 : ℤ) = 1 ∧
    (onCount 41 5 : ℤ) = 8 ∧ (onCount 41 6 : ℤ) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.a266616_r0 0 (by norm_num)
  · have := OMA.a266616_r1 1 (by norm_num); simpa using this
  · exact OMA.a266616_r2 2 (by norm_num)
  · have := OMA.a266616_r3 3 (by norm_num); simpa using this
  · exact OMA.a266616_r0 4 (by norm_num)
  · have := OMA.a266616_r1 5 (by norm_num); simpa using this
  · exact OMA.a266616_r2 6 (by norm_num)

theorem OMA.a266616_rec (m : ℕ) : a (m + 6) = a (m + 4) + a (m + 2) - a m := by
  unfold a
  have h := OMA.a266616_crec m
  push_cast
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a266616.main := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := OMA.a266616_cvals
  have v0 : a 0 = 0 := by unfold a; rw [c0]; norm_num
  have v1 : a 1 = 3 := by unfold a; rw [c1]; norm_num
  have v2 : a 2 = 3 := by unfold a; rw [c2]; norm_num
  have v3 : a 3 = 4 := by unfold a; rw [c3]; norm_num
  have v4 : a 4 = 8 := by unfold a; rw [c4]; norm_num
  have v5 : a 5 = 3 := by unfold a; rw [c5]; norm_num
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have h := OMA.a266616_rec m
    have s2 : m + 6 - 2 = m + 4 := by omega
    have s4 : m + 6 - 4 = m + 2 := by omega
    have s6 : m + 6 - 6 = m := by omega
    rw [s2, s4, s6, h]
    push_cast
    ring
  ·
    have k3 : (3 : ℚ⟦X⟧) = C (3 : ℚ) := (map_ofNat C 3).symm
    have k4 : (4 : ℚ⟦X⟧) = C (4 : ℚ) := (map_ofNat C 4).symm
    have k5 : (5 : ℚ⟦X⟧) = C (5 : ℚ) := (map_ofNat C 5).symm
    have e1 : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X ^ 2)) =
    PowerSeries.mk (fun n => (a n : ℚ)) - PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 2 - PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 4 + PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 6 := by ring
    have e2 : (X * (3 + 3 * X + X ^ 2 + 5 * X ^ 3 - 4 * X ^ 4) : ℚ⟦X⟧) =
    (3 : ℚ⟦X⟧) * (1 * X ^ 1) + (3 : ℚ⟦X⟧) * (1 * X ^ 2) + 1 * X ^ 3 + (5 : ℚ⟦X⟧) * (1 * X ^ 4) - (4 : ℚ⟦X⟧) * (1 * X ^ 5) := by ring
    rw [e1, e2, k3, k4, k5]
    ext n
    simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
    match n with
    | 0 => simp [v0] <;> norm_num
    | 1 => simp [v0, v1] <;> norm_num
    | 2 => simp [v0, v1, v2] <;> norm_num
    | 3 => simp [v0, v1, v2, v3] <;> norm_num
    | 4 => simp [v0, v1, v2, v3, v4] <;> norm_num
    | 5 => simp [v0, v1, v2, v3, v4, v5] <;> norm_num
    | (m + 6) =>
      have h := OMA.a266616_rec m
      have hq : (a (m + 6) : ℚ) = a (m + 4) + a (m + 2) - a m := by exact_mod_cast h
      have s1 : m + 6 - 1 = m + 5 := by omega
      have c1 : (1 : ℕ) ≤ m + 6 := by omega
      have t1 : ¬ (m + 5 = 0) := by omega
      have s2 : m + 6 - 2 = m + 4 := by omega
      have c2 : (2 : ℕ) ≤ m + 6 := by omega
      have t2 : ¬ (m + 4 = 0) := by omega
      have s3 : m + 6 - 3 = m + 3 := by omega
      have c3 : (3 : ℕ) ≤ m + 6 := by omega
      have t3 : ¬ (m + 3 = 0) := by omega
      have s4 : m + 6 - 4 = m + 2 := by omega
      have c4 : (4 : ℕ) ≤ m + 6 := by omega
      have t4 : ¬ (m + 2 = 0) := by omega
      have s5 : m + 6 - 5 = m + 1 := by omega
      have c5 : (5 : ℕ) ≤ m + 6 := by omega
      have t5 : ¬ (m + 1 = 0) := by omega
      have s6 : m + 6 - 6 = m := by omega
      have c6 : (6 : ℕ) ≤ m + 6 := by omega
      have t0 : ¬ (m + 6 = 0) := by omega
      simp only [s1, c1, t1, s2, c2, t2, s3, c3, t3, s4, c4, t4, s5, c5, t5, s6, c6, t0, if_true, zero_le, if_false, Nat.sub_zero]
      rw [hq]; ring
