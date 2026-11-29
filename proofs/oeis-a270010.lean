import OMAStatements.S_oeis_a270010
import Mathlib

open OMA.S_oeis_a270010 PowerSeries

/-- If all five cells of a neighbourhood are in the blinking state, so is the centre one step later. -/
theorem OMA.a270010_step (t : ℕ) (i j : ℤ)
    (h0 : cell 7 t i j = decide (t % 2 = 1)) (h1 : cell 7 t (i + 1) j = decide (t % 2 = 1))
    (h2 : cell 7 t (i - 1) j = decide (t % 2 = 1)) (h3 : cell 7 t i (j + 1) = decide (t % 2 = 1))
    (h4 : cell 7 t i (j - 1) = decide (t % 2 = 1)) :
    cell 7 (t + 1) i j = decide ((t + 1) % 2 = 1) := by
  show Nat.testBit 7 ((cell 7 t i j).toNat + 2 * ((cell 7 t (i + 1) j).toNat +
      (cell 7 t (i - 1) j).toNat + (cell 7 t i (j + 1)).toNat + (cell 7 t i (j - 1)).toNat)) = _
  rw [h0, h1, h2, h3, h4]
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [show (t + 1) % 2 = 1 by omega, h]; decide
  · rw [show (t + 1) % 2 = 0 by omega, h]; decide

/-- Outside the light cone the cells are in the background state, which blinks. -/
theorem OMA.a270010_bg : ∀ t : ℕ, ∀ i j : ℤ,
    ((t : ℤ) < i + j ∨ (t : ℤ) < i - j ∨ (t : ℤ) < -i + j ∨ (t : ℤ) < -i - j) →
    cell 7 t i j = decide (t % 2 = 1) := by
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
    exact OMA.a270010_step t i j (ih i j (by omega)) (ih (i + 1) j (by omega)) (ih (i - 1) j (by omega))
      (ih i (j + 1) (by omega)) (ih i (j - 1) (by omega))

set_option maxRecDepth 100000 in
/-- From step 1 on, the whole plane blinks. -/
theorem OMA.a270010_unif : ∀ t : ℕ, 1 ≤ t → ∀ i j : ℤ, cell 7 t i j = decide (t % 2 = 1) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro i j
    by_cases hout : ((1 : ℕ) : ℤ) < i + j ∨ ((1 : ℕ) : ℤ) < i - j ∨ ((1 : ℕ) : ℤ) < -i + j ∨ ((1 : ℕ) : ℤ) < -i - j
    · exact OMA.a270010_bg 1 i j hout
    · have hi1 : -1 ≤ i := by omega
      have hi2 : i ≤ 1 := by omega
      have hj1 : -1 ≤ j := by omega
      have hj2 : j ≤ 1 := by omega
      interval_cases i <;> interval_cases j <;> decide
  | succ t ht ih =>
    intro i j
    exact OMA.a270010_step t i j (ih i j) (ih (i + 1) j) (ih (i - 1) j) (ih i (j + 1)) (ih i (j - 1))

theorem OMA.a270010_cnt (t : ℕ) (ht : 1 ≤ t) :
    onCount 7 t = if t % 2 = 1 then (2 * t + 1) ^ 2 else 0 := by
  unfold onCount
  simp only [OMA.a270010_unif t ht]
  by_cases h : t % 2 = 1
  · simp [h, pow_two]
  · simp [h]

set_option maxRecDepth 100000 in
theorem OMA.a270010_c0 : onCount 7 0 = 1 := by decide

theorem OMA.a270010_val (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = if n % 2 = 1 then (2 * (n : ℚ) + 1) ^ 2 else 0 := by
  unfold a
  rw [OMA.a270010_cnt n hn]
  split_ifs <;> push_cast <;> ring

theorem OMA.a270010_p1 : ∀ n : ℕ, 1 ≤ n →
    (a n : ℚ) = -1 * ((-1 + (-1 : ℚ) ^ n) * (1 + 2 * (n : ℚ)) ^ 2) / 2 := by
  intro n hn
  rw [OMA.a270010_val n hn]
  rcases Nat.even_or_odd n with he | ho
  · rw [if_neg (by have := Nat.even_iff.mp he; omega), Even.neg_one_pow he]; ring
  · rw [if_pos (Nat.odd_iff.mp ho), Odd.neg_one_pow ho]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a270010.main := by
  have v0 : a 0 = 1 := by unfold a; rw [OMA.a270010_c0]; rfl
  have hv : ∀ n : ℕ, 1 ≤ n → a n = if n % 2 = 1 then (2 * (n : ℤ) + 1) ^ 2 else 0 := by
    intro n hn
    unfold a
    rw [OMA.a270010_cnt n hn]
    split_ifs <;> push_cast <;> ring
  have v1 : a 1 = 9 := by rw [hv 1 (by norm_num)]; norm_num
  have v2 : a 2 = 0 := by rw [hv 2 (by norm_num)]; norm_num
  have v3 : a 3 = 49 := by rw [hv 3 (by norm_num)]; norm_num
  have v4 : a 4 = 0 := by rw [hv 4 (by norm_num)]; norm_num
  have v5 : a 5 = 121 := by rw [hv 5 (by norm_num)]; norm_num
  have v6 : a 6 = 0 := by rw [hv 6 (by norm_num)]; norm_num
  have hrec : ∀ m : ℕ, (a (m + 7) : ℚ) = 3 * a (m + 5) - 3 * a (m + 3) + a (m + 1) := by
    intro m
    rw [OMA.a270010_p1 (m + 7) (by omega), OMA.a270010_p1 (m + 5) (by omega),
      OMA.a270010_p1 (m + 3) (by omega), OMA.a270010_p1 (m + 1) (by omega)]
    push_cast
    ring
  refine ⟨OMA.a270010_p1, ?_, ?_, ?_, ?_⟩
  · intro n hn he
    rw [OMA.a270010_p1 n hn, Even.neg_one_pow he]; ring
  · intro n ho
    have hn : 1 ≤ n := by have := Nat.odd_iff.mp ho; omega
    rw [OMA.a270010_p1 n hn, Odd.neg_one_pow ho]; ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have e2 : m + 7 - 2 = m + 5 := by omega
    have e4 : m + 7 - 4 = m + 3 := by omega
    have e6 : m + 7 - 6 = m + 1 := by omega
    rw [e2, e4, e6]
    exact hrec m
  · have hP : ((1 - X) ^ 3 * (1 + X) ^ 3 : ℚ⟦X⟧) = 1 - 3 * X ^ 2 + 3 * X ^ 4 - X ^ 6 := by ring
    rw [hP]
    have k3 : (3 : ℚ⟦X⟧) = C (3 : ℚ) := (map_ofNat C 3).symm
    have k9 : (9 : ℚ⟦X⟧) = C (9 : ℚ) := (map_ofNat C 9).symm
    have k22 : (22 : ℚ⟦X⟧) = C (22 : ℚ) := (map_ofNat C 22).symm
    have e1 : PowerSeries.mk (fun n => (a n : ℚ)) * (1 - 3 * X ^ 2 + 3 * X ^ 4 - X ^ 6) =
    PowerSeries.mk (fun n => (a n : ℚ)) - (3 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 2) + (3 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 4) - PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 6 := by ring
    have e2 : (1 + 9 * X - 3 * X ^ 2 + 22 * X ^ 3 + 3 * X ^ 4 + X ^ 5 - X ^ 6 : ℚ⟦X⟧) =
    1 * X ^ 0 + (9 : ℚ⟦X⟧) * (1 * X ^ 1) - (3 : ℚ⟦X⟧) * (1 * X ^ 2) + (22 : ℚ⟦X⟧) * (1 * X ^ 3) + (3 : ℚ⟦X⟧) * (1 * X ^ 4) + 1 * X ^ 5 - 1 * X ^ 6 := by ring
    rw [e1, e2, k3, k9, k22]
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
    | (m + 7) =>
      have h := hrec m
      have hq : (a (m + 7) : ℚ) = 3 * a (m + 5) - 3 * a (m + 3) + a (m + 1) := by exact_mod_cast h
      have s1 : m + 7 - 1 = m + 6 := by omega
      have c1 : (1 : ℕ) ≤ m + 7 := by omega
      have t1 : ¬ (m + 6 = 0) := by omega
      have s2 : m + 7 - 2 = m + 5 := by omega
      have c2 : (2 : ℕ) ≤ m + 7 := by omega
      have t2 : ¬ (m + 5 = 0) := by omega
      have s3 : m + 7 - 3 = m + 4 := by omega
      have c3 : (3 : ℕ) ≤ m + 7 := by omega
      have t3 : ¬ (m + 4 = 0) := by omega
      have s4 : m + 7 - 4 = m + 3 := by omega
      have c4 : (4 : ℕ) ≤ m + 7 := by omega
      have t4 : ¬ (m + 3 = 0) := by omega
      have s5 : m + 7 - 5 = m + 2 := by omega
      have c5 : (5 : ℕ) ≤ m + 7 := by omega
      have t5 : ¬ (m + 2 = 0) := by omega
      have s6 : m + 7 - 6 = m + 1 := by omega
      have c6 : (6 : ℕ) ≤ m + 7 := by omega
      have t6 : ¬ (m + 1 = 0) := by omega
      have s7 : m + 7 - 7 = m := by omega
      have c7 : (7 : ℕ) ≤ m + 7 := by omega
      have t0 : ¬ (m + 7 = 0) := by omega
      simp only [s1, c1, t1, s2, c2, t2, s3, c3, t3, s4, c4, t4, s5, c5, t5, s6, c6, t6, s7, c7, t0, if_true, zero_le, if_false, Nat.sub_zero]
      rw [hq]; ring
