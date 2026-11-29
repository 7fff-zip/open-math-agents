import OMAStatements.S_oeis_a270089
import Mathlib

open OMA.S_oeis_a270089 PowerSeries

/-- If all five cells of a neighbourhood are in the blinking state, so is the centre one step later. -/
theorem OMA.a270089_step (t : ℕ) (i j : ℤ)
    (h0 : cell 73 t i j = decide (t % 2 = 1)) (h1 : cell 73 t (i + 1) j = decide (t % 2 = 1))
    (h2 : cell 73 t (i - 1) j = decide (t % 2 = 1)) (h3 : cell 73 t i (j + 1) = decide (t % 2 = 1))
    (h4 : cell 73 t i (j - 1) = decide (t % 2 = 1)) :
    cell 73 (t + 1) i j = decide ((t + 1) % 2 = 1) := by
  show Nat.testBit 73 ((cell 73 t i j).toNat + 2 * ((cell 73 t (i + 1) j).toNat +
      (cell 73 t (i - 1) j).toNat + (cell 73 t i (j + 1)).toNat + (cell 73 t i (j - 1)).toNat)) = _
  rw [h0, h1, h2, h3, h4]
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [show (t + 1) % 2 = 1 by omega, h]; decide
  · rw [show (t + 1) % 2 = 0 by omega, h]; decide

/-- Outside the light cone the cells are in the background state, which blinks. -/
theorem OMA.a270089_bg : ∀ t : ℕ, ∀ i j : ℤ,
    ((t : ℤ) < i + j ∨ (t : ℤ) < i - j ∨ (t : ℤ) < -i + j ∨ (t : ℤ) < -i - j) →
    cell 73 t i j = decide (t % 2 = 1) := by
  intro t
  induction t with
  | zero =>
    intro i j h
    show decide (i = 0 ∧ j = 0) = decide (0 % 2 = 1)
    have h' : ¬ (i = 0 ∧ j = 0) := by omega
    rw [decide_eq_false h']
    decide
  | succ t ih =>
    intro i j h
    push_cast at h
    exact OMA.a270089_step t i j (ih i j (by omega)) (ih (i + 1) j (by omega)) (ih (i - 1) j (by omega))
      (ih i (j + 1) (by omega)) (ih i (j - 1) (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- From step 4 on, the whole plane blinks. -/
theorem OMA.a270089_unif : ∀ t : ℕ, 4 ≤ t → ∀ i j : ℤ, cell 73 t i j = decide (t % 2 = 1) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro i j
    by_cases hout : ((4 : ℕ) : ℤ) < i + j ∨ ((4 : ℕ) : ℤ) < i - j ∨ ((4 : ℕ) : ℤ) < -i + j ∨ ((4 : ℕ) : ℤ) < -i - j
    · exact OMA.a270089_bg 4 i j hout
    · have hi1 : -4 ≤ i := by omega
      have hi2 : i ≤ 4 := by omega
      have hj1 : -4 ≤ j := by omega
      have hj2 : j ≤ 4 := by omega
      interval_cases i <;> interval_cases j <;> decide
  | succ t ht ih =>
    intro i j
    exact OMA.a270089_step t i j (ih i j) (ih (i + 1) j) (ih (i - 1) j) (ih i (j + 1)) (ih i (j - 1))

theorem OMA.a270089_cnt (t : ℕ) (ht : 4 ≤ t) :
    onCount 73 t = if t % 2 = 1 then (2 * t + 1) ^ 2 else 0 := by
  unfold onCount
  simp only [OMA.a270089_unif t ht]
  by_cases h : t % 2 = 1
  · simp [h, pow_two]
  · simp [h]

theorem OMA.a270089_cntq (t : ℕ) (ht : 4 ≤ t) :
    (onCount 73 t : ℚ) = (2 * (t : ℚ) ^ 2 + 2 * (t : ℚ) + (1 / 2)) + (-1 : ℚ) ^ t * (-2 * (t : ℚ) ^ 2 - 2 * (t : ℚ) - (1 / 2)) := by
  rw [OMA.a270089_cnt t ht]
  rcases Nat.even_or_odd t with he | ho
  · rw [if_neg (by have := Nat.even_iff.mp he; omega), Even.neg_one_pow he]; push_cast; ring
  · rw [if_pos (Nat.odd_iff.mp ho), Odd.neg_one_pow ho]; push_cast; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a270089_c0 : onCount 73 0 = 1 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a270089_c1 : onCount 73 1 = 4 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a270089_c2 : onCount 73 2 = 5 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a270089_c3 : onCount 73 3 = 40 := by decide

theorem OMA.a270089_c4 : onCount 73 4 = 0 := by
  rw [OMA.a270089_cnt 4 (by norm_num)]
  norm_num

theorem OMA.a270089_astep (n : ℕ) : a (n + 1) = a n + (onCount 73 (n + 1) : ℤ) := by
  unfold a
  rw [Finset.sum_range_succ]

theorem OMA.a270089_vb : a 4 = 50 := by
  unfold a
  simp [Finset.sum_range_succ, OMA.a270089_c0, OMA.a270089_c1, OMA.a270089_c2, OMA.a270089_c3, OMA.a270089_c4]

theorem OMA.a270089_cf (n : ℕ) (hn : 4 ≤ n) :
    (a n : ℚ) = ((2 / 3) * (n : ℚ) ^ 3 + 2 * (n : ℚ) ^ 2 + (11 / 6) * (n : ℚ) - (29 / 4)) + (-1 : ℚ) ^ n * (-(n : ℚ) ^ 2 - 2 * (n : ℚ) - (3 / 4)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : (a 4 : ℚ) = 50 := by exact_mod_cast OMA.a270089_vb
    rw [h]
    norm_num
  | succ n hn ih =>
    rw [OMA.a270089_astep]
    push_cast
    rw [ih, OMA.a270089_cntq (n + 1) (by omega), pow_succ]
    push_cast
    ring

theorem OMA.a270089_v0 : a 0 = 1 := by
  unfold a
  simp [Finset.sum_range_succ, OMA.a270089_c0]

theorem OMA.a270089_v1 : a 1 = 5 := by
  unfold a
  simp [Finset.sum_range_succ, OMA.a270089_c0, OMA.a270089_c1]

theorem OMA.a270089_v2 : a 2 = 10 := by
  unfold a
  simp [Finset.sum_range_succ, OMA.a270089_c0, OMA.a270089_c1, OMA.a270089_c2]

theorem OMA.a270089_v3 : a 3 = 50 := by
  unfold a
  simp [Finset.sum_range_succ, OMA.a270089_c0, OMA.a270089_c1, OMA.a270089_c2, OMA.a270089_c3]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a270089.main := by
  have v0 := OMA.a270089_v0
  have v1 := OMA.a270089_v1
  have v2 := OMA.a270089_v2
  have v3 := OMA.a270089_v3
  have v4 : a 4 = 50 := by
    have h := OMA.a270089_cf 4 (by norm_num)
    have h2 : (a 4 : ℚ) = 50 := by rw [h]; norm_num
    exact_mod_cast h2
  have v5 : a 5 = 171 := by
    have h := OMA.a270089_cf 5 (by norm_num)
    have h2 : (a 5 : ℚ) = 171 := by rw [h]; norm_num
    exact_mod_cast h2
  have v6 : a 6 = 171 := by
    have h := OMA.a270089_cf 6 (by norm_num)
    have h2 : (a 6 : ℚ) = 171 := by rw [h]; norm_num
    exact_mod_cast h2
  have v7 : a 7 = 396 := by
    have h := OMA.a270089_cf 7 (by norm_num)
    have h2 : (a 7 : ℚ) = 396 := by rw [h]; norm_num
    exact_mod_cast h2
  have v8 : a 8 = 396 := by
    have h := OMA.a270089_cf 8 (by norm_num)
    have h2 : (a 8 : ℚ) = 396 := by rw [h]; norm_num
    exact_mod_cast h2
  have v9 : a 9 = 757 := by
    have h := OMA.a270089_cf 9 (by norm_num)
    have h2 : (a 9 : ℚ) = 757 := by rw [h]; norm_num
    exact_mod_cast h2
  have v10 : a 10 = 757 := by
    have h := OMA.a270089_cf 10 (by norm_num)
    have h2 : (a 10 : ℚ) = 757 := by rw [h]; norm_num
    exact_mod_cast h2
  have hgf : ∀ m : ℕ, (a (m + 11) : ℚ) = (a (m + 10) : ℚ) + 3 * (a (m + 9) : ℚ) - 3 * (a (m + 8) : ℚ) - 3 * (a (m + 7) : ℚ) + 3 * (a (m + 6) : ℚ) + (a (m + 5) : ℚ) - (a (m + 4) : ℚ) := by
    intro m
    rw [OMA.a270089_cf (m + 11) (by omega), OMA.a270089_cf (m + 10) (by omega), OMA.a270089_cf (m + 9) (by omega), OMA.a270089_cf (m + 8) (by omega), OMA.a270089_cf (m + 7) (by omega), OMA.a270089_cf (m + 6) (by omega), OMA.a270089_cf (m + 5) (by omega), OMA.a270089_cf (m + 4) (by omega)]
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rcases Nat.lt_or_ge n 4 with hlt | hge
    · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num
    · rw [OMA.a270089_cf n hge]
      rcases Nat.even_or_odd n with he | ho
      · rw [Even.neg_one_pow he]; ring
      · rw [Odd.neg_one_pow ho]; ring
  · intro n hn he
    rcases Nat.lt_or_ge n 4 with hlt | hge
    · interval_cases n <;> first | (exfalso; revert he; decide) | (simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num)
    · rw [OMA.a270089_cf n hge, Even.neg_one_pow he]; ring
  · intro n hn ho
    rcases Nat.lt_or_ge n 4 with hlt | hge
    · interval_cases n <;> first | (exfalso; revert ho; decide) | (simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num)
    · rw [OMA.a270089_cf n hge, Odd.neg_one_pow ho]; ring
  · intro n hn
    rcases Nat.lt_or_ge n 11 with hlt | hge
    · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
      have e1 : m + 11 - 1 = m + 10 := by omega
      have e2 : m + 11 - 2 = m + 9 := by omega
      have e3 : m + 11 - 3 = m + 8 := by omega
      have e4 : m + 11 - 4 = m + 7 := by omega
      have e5 : m + 11 - 5 = m + 6 := by omega
      have e6 : m + 11 - 6 = m + 5 := by omega
      have e7 : m + 11 - 7 = m + 4 := by omega
      rw [e1, e2, e3, e4, e5, e6, e7]
      rw [OMA.a270089_cf (m + 11) (by omega), OMA.a270089_cf (m + 10) (by omega), OMA.a270089_cf (m + 9) (by omega), OMA.a270089_cf (m + 8) (by omega), OMA.a270089_cf (m + 7) (by omega), OMA.a270089_cf (m + 6) (by omega), OMA.a270089_cf (m + 5) (by omega), OMA.a270089_cf (m + 4) (by omega)]
      push_cast
      ring
  · have hP : (((1 - X) ^ 4 * (1 + X) ^ 3) : ℚ⟦X⟧) = 1 - X - 3 * X ^ 2 + 3 * X ^ 3 + 3 * X ^ 4 - 3 * X ^ 5 - X ^ 6 + X ^ 7 := by ring
    have hN : ((1 + 4 * X + 2 * X ^ 2 + 28 * X ^ 3 - 12 * X ^ 4 + 13 * X ^ 5 + 14 * X ^ 6 - 22 * X ^ 7 - 5 * X ^ 8 + 9 * X ^ 9) : ℚ⟦X⟧) = 1 + 4 * X + 2 * X ^ 2 + 28 * X ^ 3 - 12 * X ^ 4 + 13 * X ^ 5 + 14 * X ^ 6 - 22 * X ^ 7 - 5 * X ^ 8 + 9 * X ^ 9 := by ring
    rw [hP, hN]
    have k2 : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat C 2).symm
    have k3 : (3 : ℚ⟦X⟧) = C (3 : ℚ) := (map_ofNat C 3).symm
    have k4 : (4 : ℚ⟦X⟧) = C (4 : ℚ) := (map_ofNat C 4).symm
    have k5 : (5 : ℚ⟦X⟧) = C (5 : ℚ) := (map_ofNat C 5).symm
    have k9 : (9 : ℚ⟦X⟧) = C (9 : ℚ) := (map_ofNat C 9).symm
    have k12 : (12 : ℚ⟦X⟧) = C (12 : ℚ) := (map_ofNat C 12).symm
    have k13 : (13 : ℚ⟦X⟧) = C (13 : ℚ) := (map_ofNat C 13).symm
    have k14 : (14 : ℚ⟦X⟧) = C (14 : ℚ) := (map_ofNat C 14).symm
    have k22 : (22 : ℚ⟦X⟧) = C (22 : ℚ) := (map_ofNat C 22).symm
    have k28 : (28 : ℚ⟦X⟧) = C (28 : ℚ) := (map_ofNat C 28).symm
    have e1 : PowerSeries.mk (fun n => (a n : ℚ)) * (1 - X - 3 * X ^ 2 + 3 * X ^ 3 + 3 * X ^ 4 - 3 * X ^ 5 - X ^ 6 + X ^ 7) =
    PowerSeries.mk (fun n => (a n : ℚ)) - PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 1 - (3 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 2) + (3 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 3) + (3 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 4) - (3 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 5) - PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 6 + PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 7 := by ring
    have e2 : (1 + 4 * X + 2 * X ^ 2 + 28 * X ^ 3 - 12 * X ^ 4 + 13 * X ^ 5 + 14 * X ^ 6 - 22 * X ^ 7 - 5 * X ^ 8 + 9 * X ^ 9 : ℚ⟦X⟧) =
    1 * X ^ 0 + (4 : ℚ⟦X⟧) * (1 * X ^ 1) + (2 : ℚ⟦X⟧) * (1 * X ^ 2) + (28 : ℚ⟦X⟧) * (1 * X ^ 3) - (12 : ℚ⟦X⟧) * (1 * X ^ 4) + (13 : ℚ⟦X⟧) * (1 * X ^ 5) + (14 : ℚ⟦X⟧) * (1 * X ^ 6) - (22 : ℚ⟦X⟧) * (1 * X ^ 7) - (5 : ℚ⟦X⟧) * (1 * X ^ 8) + (9 : ℚ⟦X⟧) * (1 * X ^ 9) := by ring
    rw [e1, e2, k2, k3, k4, k5, k9, k12, k13, k14, k22, k28]
    ext n
    simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
    match n with
    | 0 => simp [v0] <;> norm_num
    | 1 => simp [v0, v1] <;> norm_num
    | 2 => simp [v0, v1, v2] <;> norm_num
    | 3 => simp [v0, v1, v2, v3] <;> norm_num
    | 4 => simp [v0, v1, v2, v3, v4] <;> norm_num
    | 5 => simp [v0, v1, v2, v3, v4, v5] <;> norm_num
    | 6 => simp [v0, v1, v2, v3, v4, v5, v6] <;> norm_num
    | 7 => simp [v0, v1, v2, v3, v4, v5, v6, v7] <;> norm_num
    | 8 => simp [v0, v1, v2, v3, v4, v5, v6, v7, v8] <;> norm_num
    | 9 => simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] <;> norm_num
    | 10 => simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num
    | (m + 11) =>
      have hq := hgf m
      have s1 : m + 11 - 1 = m + 10 := by omega
      have c1 : (1 : ℕ) ≤ m + 11 := by omega
      have t1 : ¬ (m + 10 = 0) := by omega
      have s2 : m + 11 - 2 = m + 9 := by omega
      have c2 : (2 : ℕ) ≤ m + 11 := by omega
      have t2 : ¬ (m + 9 = 0) := by omega
      have s3 : m + 11 - 3 = m + 8 := by omega
      have c3 : (3 : ℕ) ≤ m + 11 := by omega
      have t3 : ¬ (m + 8 = 0) := by omega
      have s4 : m + 11 - 4 = m + 7 := by omega
      have c4 : (4 : ℕ) ≤ m + 11 := by omega
      have t4 : ¬ (m + 7 = 0) := by omega
      have s5 : m + 11 - 5 = m + 6 := by omega
      have c5 : (5 : ℕ) ≤ m + 11 := by omega
      have t5 : ¬ (m + 6 = 0) := by omega
      have s6 : m + 11 - 6 = m + 5 := by omega
      have c6 : (6 : ℕ) ≤ m + 11 := by omega
      have t6 : ¬ (m + 5 = 0) := by omega
      have s7 : m + 11 - 7 = m + 4 := by omega
      have c7 : (7 : ℕ) ≤ m + 11 := by omega
      have t7 : ¬ (m + 4 = 0) := by omega
      have s8 : m + 11 - 8 = m + 3 := by omega
      have c8 : (8 : ℕ) ≤ m + 11 := by omega
      have t8 : ¬ (m + 3 = 0) := by omega
      have s9 : m + 11 - 9 = m + 2 := by omega
      have c9 : (9 : ℕ) ≤ m + 11 := by omega
      have t9 : ¬ (m + 2 = 0) := by omega
      have s10 : m + 11 - 10 = m + 1 := by omega
      have c10 : (10 : ℕ) ≤ m + 11 := by omega
      have t10 : ¬ (m + 1 = 0) := by omega
      have s11 : m + 11 - 11 = m := by omega
      have c11 : (11 : ℕ) ≤ m + 11 := by omega
      have t0 : ¬ (m + 11 = 0) := by omega
      simp only [s1, c1, t1, s2, c2, t2, s3, c3, t3, s4, c4, t4, s5, c5, t5, s6, c6, t6, s7, c7, t7, s8, c8, t8, s9, c9, t9, s10, c10, t10, s11, c11, t0, if_true, zero_le, if_false, Nat.sub_zero]
      rw [hq]; ring
