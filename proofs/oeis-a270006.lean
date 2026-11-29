import OMAStatements.S_oeis_a270006
import Mathlib

open OMA.S_oeis_a270006 PowerSeries

/-- If all five cells of a neighbourhood are in the blinking state, so is the centre one step later. -/
theorem OMA.a270006_step (t : ℕ) (i j : ℤ)
    (h0 : cell 5 t i j = decide (t % 2 = 1)) (h1 : cell 5 t (i + 1) j = decide (t % 2 = 1))
    (h2 : cell 5 t (i - 1) j = decide (t % 2 = 1)) (h3 : cell 5 t i (j + 1) = decide (t % 2 = 1))
    (h4 : cell 5 t i (j - 1) = decide (t % 2 = 1)) :
    cell 5 (t + 1) i j = decide ((t + 1) % 2 = 1) := by
  show Nat.testBit 5 ((cell 5 t i j).toNat + 2 * ((cell 5 t (i + 1) j).toNat +
      (cell 5 t (i - 1) j).toNat + (cell 5 t i (j + 1)).toNat + (cell 5 t i (j - 1)).toNat)) = _
  rw [h0, h1, h2, h3, h4]
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [show (t + 1) % 2 = 1 by omega, h]; decide
  · rw [show (t + 1) % 2 = 0 by omega, h]; decide

/-- Outside the light cone the cells are in the background state, which blinks. -/
theorem OMA.a270006_bg : ∀ t : ℕ, ∀ i j : ℤ,
    ((t : ℤ) < i + j ∨ (t : ℤ) < i - j ∨ (t : ℤ) < -i + j ∨ (t : ℤ) < -i - j) →
    cell 5 t i j = decide (t % 2 = 1) := by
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
    exact OMA.a270006_step t i j (ih i j (by omega)) (ih (i + 1) j (by omega)) (ih (i - 1) j (by omega))
      (ih i (j + 1) (by omega)) (ih i (j - 1) (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- From step 2 on, the whole plane blinks. -/
theorem OMA.a270006_unif : ∀ t : ℕ, 2 ≤ t → ∀ i j : ℤ, cell 5 t i j = decide (t % 2 = 1) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro i j
    by_cases hout : ((2 : ℕ) : ℤ) < i + j ∨ ((2 : ℕ) : ℤ) < i - j ∨ ((2 : ℕ) : ℤ) < -i + j ∨ ((2 : ℕ) : ℤ) < -i - j
    · exact OMA.a270006_bg 2 i j hout
    · have hi1 : -2 ≤ i := by omega
      have hi2 : i ≤ 2 := by omega
      have hj1 : -2 ≤ j := by omega
      have hj2 : j ≤ 2 := by omega
      interval_cases i <;> interval_cases j <;> decide
  | succ t ht ih =>
    intro i j
    exact OMA.a270006_step t i j (ih i j) (ih (i + 1) j) (ih (i - 1) j) (ih i (j + 1)) (ih i (j - 1))

theorem OMA.a270006_cnt (t : ℕ) (ht : 2 ≤ t) :
    onCount 5 t = if t % 2 = 1 then (2 * t + 1) ^ 2 else 0 := by
  unfold onCount
  simp only [OMA.a270006_unif t ht]
  by_cases h : t % 2 = 1
  · simp [h, pow_two]
  · simp [h]

theorem OMA.a270006_cntq (t : ℕ) (ht : 2 ≤ t) :
    (onCount 5 t : ℚ) = (2 * (t : ℚ) ^ 2 + 2 * (t : ℚ) + (1 / 2)) + (-1 : ℚ) ^ t * (-2 * (t : ℚ) ^ 2 - 2 * (t : ℚ) - (1 / 2)) := by
  rw [OMA.a270006_cnt t ht]
  rcases Nat.even_or_odd t with he | ho
  · rw [if_neg (by have := Nat.even_iff.mp he; omega), Even.neg_one_pow he]; push_cast; ring
  · rw [if_pos (Nat.odd_iff.mp ho), Odd.neg_one_pow ho]; push_cast; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a270006_c0 : onCount 5 0 = 1 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a270006_c1 : onCount 5 1 = 8 := by decide

theorem OMA.a270006_c2 : onCount 5 2 = 0 := by
  rw [OMA.a270006_cnt 2 (by norm_num)]
  norm_num

theorem OMA.a270006_cf (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) = (2 * (n : ℚ) ^ 2 + 2 * (n : ℚ) + (1 / 2)) + (-1 : ℚ) ^ n * (-2 * (n : ℚ) ^ 2 - 2 * (n : ℚ) - (1 / 2)) := by
  unfold a
  push_cast
  rw [OMA.a270006_cntq n hn]

theorem OMA.a270006_v0 : a 0 = 1 := by
  unfold a
  rw [OMA.a270006_c0]
  norm_num

theorem OMA.a270006_v1 : a 1 = 8 := by
  unfold a
  rw [OMA.a270006_c1]
  norm_num

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a270006.main := by
  have v0 := OMA.a270006_v0
  have v1 := OMA.a270006_v1
  have v2 : a 2 = 0 := by
    have h := OMA.a270006_cf 2 (by norm_num)
    have h2 : (a 2 : ℚ) = 0 := by rw [h]; norm_num
    exact_mod_cast h2
  have v3 : a 3 = 49 := by
    have h := OMA.a270006_cf 3 (by norm_num)
    have h2 : (a 3 : ℚ) = 49 := by rw [h]; norm_num
    exact_mod_cast h2
  have v4 : a 4 = 0 := by
    have h := OMA.a270006_cf 4 (by norm_num)
    have h2 : (a 4 : ℚ) = 0 := by rw [h]; norm_num
    exact_mod_cast h2
  have v5 : a 5 = 121 := by
    have h := OMA.a270006_cf 5 (by norm_num)
    have h2 : (a 5 : ℚ) = 121 := by rw [h]; norm_num
    exact_mod_cast h2
  have v6 : a 6 = 0 := by
    have h := OMA.a270006_cf 6 (by norm_num)
    have h2 : (a 6 : ℚ) = 0 := by rw [h]; norm_num
    exact_mod_cast h2
  have v7 : a 7 = 225 := by
    have h := OMA.a270006_cf 7 (by norm_num)
    have h2 : (a 7 : ℚ) = 225 := by rw [h]; norm_num
    exact_mod_cast h2
  have hgf : ∀ m : ℕ, (a (m + 8) : ℚ) = 3 * (a (m + 6) : ℚ) - 3 * (a (m + 4) : ℚ) + (a (m + 2) : ℚ) := by
    intro m
    rw [OMA.a270006_cf (m + 8) (by omega), OMA.a270006_cf (m + 6) (by omega), OMA.a270006_cf (m + 4) (by omega), OMA.a270006_cf (m + 2) (by omega)]
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [OMA.a270006_cf n (by omega)]
    rcases Nat.even_or_odd n with he | ho
    · rw [Even.neg_one_pow he]; ring
    · rw [Odd.neg_one_pow ho]; ring
  · intro n hn he
    rw [OMA.a270006_cf n (by omega), Even.neg_one_pow he]; ring
  · intro n hn ho
    rw [OMA.a270006_cf n (by omega), Odd.neg_one_pow ho]; ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have e2 : m + 8 - 2 = m + 6 := by omega
    have e4 : m + 8 - 4 = m + 4 := by omega
    have e6 : m + 8 - 6 = m + 2 := by omega
    rw [e2, e4, e6]
    rw [OMA.a270006_cf (m + 8) (by omega), OMA.a270006_cf (m + 6) (by omega), OMA.a270006_cf (m + 4) (by omega), OMA.a270006_cf (m + 2) (by omega)]
    push_cast
    ring
  · have hP : (((1 - X) ^ 3 * (1 + X) ^ 3) : ℚ⟦X⟧) = 1 - 3 * X ^ 2 + 3 * X ^ 4 - X ^ 6 := by ring
    have hN : ((1 + 8 * X - 3 * X ^ 2 + 25 * X ^ 3 + 3 * X ^ 4 - 2 * X ^ 5 - X ^ 6 + X ^ 7) : ℚ⟦X⟧) = 1 + 8 * X - 3 * X ^ 2 + 25 * X ^ 3 + 3 * X ^ 4 - 2 * X ^ 5 - X ^ 6 + X ^ 7 := by ring
    rw [hP, hN]
    have k2 : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat C 2).symm
    have k3 : (3 : ℚ⟦X⟧) = C (3 : ℚ) := (map_ofNat C 3).symm
    have k8 : (8 : ℚ⟦X⟧) = C (8 : ℚ) := (map_ofNat C 8).symm
    have k25 : (25 : ℚ⟦X⟧) = C (25 : ℚ) := (map_ofNat C 25).symm
    have e1 : PowerSeries.mk (fun n => (a n : ℚ)) * (1 - 3 * X ^ 2 + 3 * X ^ 4 - X ^ 6) =
    PowerSeries.mk (fun n => (a n : ℚ)) - (3 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 2) + (3 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 4) - PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 6 := by ring
    have e2 : (1 + 8 * X - 3 * X ^ 2 + 25 * X ^ 3 + 3 * X ^ 4 - 2 * X ^ 5 - X ^ 6 + X ^ 7 : ℚ⟦X⟧) =
    1 * X ^ 0 + (8 : ℚ⟦X⟧) * (1 * X ^ 1) - (3 : ℚ⟦X⟧) * (1 * X ^ 2) + (25 : ℚ⟦X⟧) * (1 * X ^ 3) + (3 : ℚ⟦X⟧) * (1 * X ^ 4) - (2 : ℚ⟦X⟧) * (1 * X ^ 5) - 1 * X ^ 6 + 1 * X ^ 7 := by ring
    rw [e1, e2, k2, k3, k8, k25]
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
    | (m + 8) =>
      have hq := hgf m
      have s1 : m + 8 - 1 = m + 7 := by omega
      have c1 : (1 : ℕ) ≤ m + 8 := by omega
      have t1 : ¬ (m + 7 = 0) := by omega
      have s2 : m + 8 - 2 = m + 6 := by omega
      have c2 : (2 : ℕ) ≤ m + 8 := by omega
      have t2 : ¬ (m + 6 = 0) := by omega
      have s3 : m + 8 - 3 = m + 5 := by omega
      have c3 : (3 : ℕ) ≤ m + 8 := by omega
      have t3 : ¬ (m + 5 = 0) := by omega
      have s4 : m + 8 - 4 = m + 4 := by omega
      have c4 : (4 : ℕ) ≤ m + 8 := by omega
      have t4 : ¬ (m + 4 = 0) := by omega
      have s5 : m + 8 - 5 = m + 3 := by omega
      have c5 : (5 : ℕ) ≤ m + 8 := by omega
      have t5 : ¬ (m + 3 = 0) := by omega
      have s6 : m + 8 - 6 = m + 2 := by omega
      have c6 : (6 : ℕ) ≤ m + 8 := by omega
      have t6 : ¬ (m + 2 = 0) := by omega
      have s7 : m + 8 - 7 = m + 1 := by omega
      have c7 : (7 : ℕ) ≤ m + 8 := by omega
      have t7 : ¬ (m + 1 = 0) := by omega
      have s8 : m + 8 - 8 = m := by omega
      have c8 : (8 : ℕ) ≤ m + 8 := by omega
      have t0 : ¬ (m + 8 = 0) := by omega
      simp only [s1, c1, t1, s2, c2, t2, s3, c3, t3, s4, c4, t4, s5, c5, t5, s6, c6, t6, s7, c7, t7, s8, c8, t0, if_true, zero_le, if_false, Nat.sub_zero]
      rw [hq]; ring
