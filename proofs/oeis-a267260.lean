import OMAStatements.S_oeis_a267260
import Mathlib

open OMA.S_oeis_a267260 PowerSeries

theorem OMA.a267260_rule : ∀ l c r : Bool,
    ruleOut 111 l c r = (!l || (c && !r) || (!c && r)) := by decide

/-- Even rows are ON at `t - 6` and on `t - 4 .. t` (nonnegative positions only); odd rows are
OFF on `t - 4 .. t - 2` and at `t` (positive positions only). -/
theorem OMA.a267260_pat (t : ℕ) : ∀ i : ℤ, cell 111 t i =
    decide ((t % 2 = 0 ∧ 0 ≤ i ∧ (i = (t : ℤ) - 6 ∨ ((t : ℤ) - 4 ≤ i ∧ i ≤ (t : ℤ)))) ∨
      (t % 2 = 1 ∧ ¬ (1 ≤ i ∧ (((t : ℤ) - 4 ≤ i ∧ i ≤ (t : ℤ) - 2) ∨ i = (t : ℤ))))) := by
  induction t with
  | zero =>
    intro i
    show decide (i = 0) = _
    rw [Bool.eq_iff_iff]
    push_cast
    simp only [decide_eq_true_eq, true_and, and_true, false_and, and_false, true_or, or_true,
      false_or, or_false]
    omega
  | succ t ih =>
    intro i
    show ruleOut 111 (cell 111 t (i - 1)) (cell 111 t i) (cell 111 t (i + 1)) = _
    rw [OMA.a267260_rule, ih, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, not_not]
    push_cast
    omega

theorem OMA.a267260_cnt (t : ℕ) : (onCount 111 t : ℤ) =
    ∑ j ∈ Finset.range (2 * t + 1), if cell 111 t ((j : ℤ) - t) then (1 : ℤ) else 0 := by
  unfold onCount
  push_cast
  rfl

/-- Even rows from 6 on have exactly six ON cells. -/
theorem OMA.a267260_even (t : ℕ) (ht : t % 2 = 0) (h6 : 6 ≤ t) : (onCount 111 t : ℤ) = 6 := by
  rw [OMA.a267260_cnt]
  have h : ∀ j ∈ Finset.range (2 * t + 1),
      (if cell 111 t ((j : ℤ) - (t : ℤ)) then (1 : ℤ) else 0) =
        (if j = 2 * t - 6 then (1 : ℤ) else 0) + (if j = 2 * t - 4 then (1 : ℤ) else 0)
          + (if j = 2 * t - 3 then (1 : ℤ) else 0) + (if j = 2 * t - 2 then (1 : ℤ) else 0)
          + (if j = 2 * t - 1 then (1 : ℤ) else 0) + (if j = 2 * t then (1 : ℤ) else 0) := by
    intro j _
    rw [OMA.a267260_pat]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs <;> omega

/-- Odd rows from 5 on have exactly four OFF cells in the window. -/
theorem OMA.a267260_odd (t : ℕ) (ht : t % 2 = 1) (h5 : 5 ≤ t) :
    (onCount 111 t : ℤ) = 2 * (t : ℤ) - 3 := by
  rw [OMA.a267260_cnt]
  have h : ∀ j ∈ Finset.range (2 * t + 1),
      (if cell 111 t ((j : ℤ) - (t : ℤ)) then (1 : ℤ) else 0) =
        1 - ((if j = 2 * t - 4 then (1 : ℤ) else 0) + (if j = 2 * t - 3 then (1 : ℤ) else 0)
          + (if j = 2 * t - 2 then (1 : ℤ) else 0) + (if j = 2 * t then (1 : ℤ) else 0)) := by
    intro j _
    rw [OMA.a267260_pat]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  split_ifs <;> omega

theorem OMA.a267260_succ (n : ℕ) : a (n + 1) = a n + onCount 111 (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ]

theorem OMA.a267260_small : (onCount 111 0 : ℤ) = 1 ∧ (onCount 111 1 : ℤ) = 2 ∧
    (onCount 111 2 : ℤ) = 3 ∧ (onCount 111 3 : ℤ) = 5 ∧ (onCount 111 4 : ℤ) = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [OMA.a267260_cnt]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, OMA.a267260_pat]
    simp

theorem OMA.a267260_rec (m : ℕ) :
    a (m + 9) = a (m + 8) + 2 * a (m + 7) - 2 * a (m + 6) - a (m + 5) + a (m + 4) := by
  have h9 := OMA.a267260_succ (m + 8)
  have h7 := OMA.a267260_succ (m + 6)
  have h5 := OMA.a267260_succ (m + 4)
  rw [show m + 8 + 1 = m + 9 by ring] at h9
  rw [show m + 6 + 1 = m + 7 by ring] at h7
  rw [show m + 4 + 1 = m + 5 by ring] at h5
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have c9 := OMA.a267260_odd (m + 9) (by omega) (by omega)
    have c7 := OMA.a267260_odd (m + 7) (by omega) (by omega)
    have c5 := OMA.a267260_odd (m + 5) (by omega) (by omega)
    push_cast at c9 c7 c5
    linarith
  · have c9 := OMA.a267260_even (m + 9) (by omega) (by omega)
    have c7 := OMA.a267260_even (m + 7) (by omega) (by omega)
    have c5 := OMA.a267260_even (m + 5) (by omega) (by omega)
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a267260.main := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := OMA.a267260_small
  have c5 : (onCount 111 5 : ℤ) = 7 := by
    have := OMA.a267260_odd 5 (by norm_num) (by norm_num); simpa using this
  have c6 : (onCount 111 6 : ℤ) = 6 := OMA.a267260_even 6 (by norm_num) (by norm_num)
  have c7 : (onCount 111 7 : ℤ) = 11 := by
    have := OMA.a267260_odd 7 (by norm_num) (by norm_num); simpa using this
  have c8 : (onCount 111 8 : ℤ) = 6 := OMA.a267260_even 8 (by norm_num) (by norm_num)
  have v0 : a 0 = 1 := by
    unfold a
    simp [c0]
  have v1 : a 1 = 3 := by rw [OMA.a267260_succ, v0, c1]; norm_num
  have v2 : a 2 = 6 := by rw [OMA.a267260_succ, v1, c2]; norm_num
  have v3 : a 3 = 11 := by rw [OMA.a267260_succ, v2, c3]; norm_num
  have v4 : a 4 = 16 := by rw [OMA.a267260_succ, v3, c4]; norm_num
  have v5 : a 5 = 23 := by rw [OMA.a267260_succ, v4, c5]; norm_num
  have v6 : a 6 = 29 := by rw [OMA.a267260_succ, v5, c6]; norm_num
  have v7 : a 7 = 40 := by rw [OMA.a267260_succ, v6, c7]; norm_num
  have v8 : a 8 = 46 := by rw [OMA.a267260_succ, v7, c8]; norm_num
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 4 := ⟨n - 4, by omega⟩
    induction t with
    | zero =>
      rw [show 0 + 4 = 4 by norm_num, v4]
      norm_num
    | succ t ih =>
      have ih' := ih (by omega)
      have hs := OMA.a267260_succ (t + 4)
      have hq : (a (t + 1 + 4) : ℚ) = a (t + 4) + (onCount 111 (t + 1 + 4) : ℤ) := by
        rw [show t + 1 + 4 = t + 4 + 1 by ring]
        exact_mod_cast hs
      rcases Nat.mod_two_eq_zero_or_one t with ht | ht
      · have hc := OMA.a267260_odd (t + 1 + 4) (by omega) (by omega)
        have ev : Even (t + 4) := Nat.even_iff.mpr (by omega)
        have od : Odd (t + 1 + 4) := Nat.odd_iff.mpr (by omega)
        rw [hq, hc, ih', ev.neg_one_pow, od.neg_one_pow]
        push_cast
        ring
      · have hc := OMA.a267260_even (t + 1 + 4) (by omega) (by omega)
        have od : Odd (t + 4) := Nat.odd_iff.mpr (by omega)
        have ev : Even (t + 1 + 4) := Nat.even_iff.mpr (by omega)
        rw [hq, hc, ih', ev.neg_one_pow, od.neg_one_pow]
        push_cast
        ring
  · have k2 : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat C 2).symm
    have e1 : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) ^ 3 * (1 + X) ^ 2) =
        PowerSeries.mk (fun n => (a n : ℚ))
          - PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 1
          - (2 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 2)
          + (2 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 3)
          + PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 4
          - PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 5 := by ring
    have e2 : (1 + 2 * X + X ^ 2 + X ^ 3 - X ^ 5 - X ^ 6 + 2 * X ^ 7 - X ^ 8 : ℚ⟦X⟧) =
        1 * X ^ 0 + (2 : ℚ⟦X⟧) * (1 * X ^ 1) + 1 * X ^ 2 + 1 * X ^ 3 - 1 * X ^ 5 - 1 * X ^ 6
          + (2 : ℚ⟦X⟧) * (1 * X ^ 7) - 1 * X ^ 8 := by ring
    rw [e1, e2, k2]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
    match n with
    | 0 => simp [v0]
    | 1 => simp [v0, v1] <;> norm_num
    | 2 => simp [v0, v1, v2] <;> norm_num
    | 3 => simp [v0, v1, v2, v3] <;> norm_num
    | 4 => simp [v0, v1, v2, v3, v4] <;> norm_num
    | 5 => simp [v0, v1, v2, v3, v4, v5] <;> norm_num
    | 6 => simp [v1, v2, v3, v4, v5, v6] <;> norm_num
    | 7 => simp [v2, v3, v4, v5, v6, v7] <;> norm_num
    | 8 => simp [v3, v4, v5, v6, v7, v8] <;> norm_num
    | (m + 9) =>
      have h := OMA.a267260_rec m
      have hq : (a (m + 9) : ℚ) =
          a (m + 8) + 2 * a (m + 7) - 2 * a (m + 6) - a (m + 5) + a (m + 4) := by
        exact_mod_cast h
      have s1 : m + 9 - 1 = m + 8 := by omega
      have s2 : m + 9 - 2 = m + 7 := by omega
      have s3 : m + 9 - 3 = m + 6 := by omega
      have s4 : m + 9 - 4 = m + 5 := by omega
      have s5 : m + 9 - 5 = m + 4 := by omega
      have c1' : (1 : ℕ) ≤ m + 9 := by omega
      have c2' : (2 : ℕ) ≤ m + 9 := by omega
      have c3' : (3 : ℕ) ≤ m + 9 := by omega
      have c4' : (4 : ℕ) ≤ m + 9 := by omega
      have c5' : (5 : ℕ) ≤ m + 9 := by omega
      have c6' : (6 : ℕ) ≤ m + 9 := by omega
      have c7' : (7 : ℕ) ≤ m + 9 := by omega
      have c8' : (8 : ℕ) ≤ m + 9 := by omega
      have t0 : ¬ (m + 9 = 0) := by omega
      have t1 : ¬ (m + 8 = 0) := by omega
      have t2 : ¬ (m + 7 = 0) := by omega
      have t3 : ¬ (m + 6 = 0) := by omega
      have t5 : ¬ (m + 4 = 0) := by omega
      have t6 : ¬ (m + 9 - 6 = 0) := by omega
      have t7 : ¬ (m + 9 - 7 = 0) := by omega
      have t8 : ¬ (m + 9 - 8 = 0) := by omega
      have t4 : ¬ (m + 5 = 0) := by omega
      simp only [s1, s2, s3, s4, s5, c1', c2', c3', c4', c5', c6', c7', c8', if_true, zero_le,
        t0, t1, t2, t3, t4, t5, t6, t7, t8, if_false, Nat.sub_zero]
      rw [hq]; ring
