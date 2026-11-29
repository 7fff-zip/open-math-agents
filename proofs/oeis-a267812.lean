import OMAStatements.S_oeis_a267812
import Mathlib

open OMA.S_oeis_a267812 PowerSeries

theorem OMA.a267812_rule : ∀ l c r : Bool,
    ruleOut 217 l c r = ((l && c) || (!c && !r) || (c && r)) := by decide

theorem OMA.a267812_s1 (i : ℤ) : cell 217 1 i = decide (¬ (i = -1 ∨ i = 0)) := by
  show ruleOut 217 (cell 217 0 (i - 1)) (cell 217 0 i) (cell 217 0 (i + 1)) = _
  rw [OMA.a267812_rule]
  show ((decide (i - 1 = 0) && decide (i = 0)) || (!decide (i = 0) && !decide (i + 1 = 0)) ||
    (decide (i = 0) && decide (i + 1 = 0))) = _
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  omega

theorem OMA.a267812_s2 (t : ℕ) : ∀ i : ℤ, cell 217 (t + 2) i = decide (¬ (i = 0)) := by
  induction t with
  | zero =>
    intro i
    show ruleOut 217 (cell 217 1 (i - 1)) (cell 217 1 i) (cell 217 1 (i + 1)) = _
    rw [OMA.a267812_rule, OMA.a267812_s1, OMA.a267812_s1, OMA.a267812_s1, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    omega
  | succ t ih =>
    intro i
    show ruleOut 217 (cell 217 (t + 2) (i - 1)) (cell 217 (t + 2) i) (cell 217 (t + 2) (i + 1)) = _
    rw [OMA.a267812_rule, ih, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    omega

theorem OMA.a267812_geom (m : ℕ) : ∑ j ∈ Finset.range m, (2 : ℤ) ^ j = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem OMA.a267812_full (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n + 1), (2 : ℤ) ^ (2 * n - j) = 2 ^ (2 * n + 1) - 1 := by
  rw [← OMA.a267812_geom (2 * n + 1), ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  congr 1
  omega

theorem OMA.a267812_val (t : ℕ) : a (t + 2) = 2 ^ (2 * (t + 2) + 1) - 1 - 2 ^ (t + 2) := by
  unfold a
  have h : ∀ j ∈ Finset.range (2 * (t + 2) + 1),
      (if cell 217 (t + 2) ((j : ℤ) - ((t + 2 : ℕ) : ℤ)) then (2 : ℤ) ^ (2 * (t + 2) - j) else 0) =
        (2 : ℤ) ^ (2 * (t + 2) - j) - (if j = t + 2 then (2 : ℤ) ^ (2 * (t + 2) - j) else 0) := by
    intro j _
    rw [OMA.a267812_s2]
    by_cases hj : j = t + 2
    · subst hj; simp
    · have h0 : ¬ ((j : ℤ) - ((t : ℤ) + 2) = 0) := by omega
      simp [h0, hj]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, OMA.a267812_full, Finset.sum_ite_eq']
  have hm : t + 2 ∈ Finset.range (2 * (t + 2) + 1) := Finset.mem_range.mpr (by omega)
  rw [if_pos hm]
  have e : 2 * (t + 2) - (t + 2) = t + 2 := by omega
  rw [e]

theorem OMA.a267812_a0 : a 0 = 1 := by
  unfold a
  simp [cell]

theorem OMA.a267812_a1 : a 1 = 1 := by
  unfold a
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, OMA.a267812_s1]
  simp

theorem OMA.a267812_rec (m : ℕ) :
    a (m + 5) = 7 * a (m + 4) - 14 * a (m + 3) + 8 * a (m + 2) := by
  rw [show m + 5 = (m + 3) + 2 by ring, show m + 4 = (m + 2) + 2 by ring,
    show m + 3 = (m + 1) + 2 by ring, OMA.a267812_val, OMA.a267812_val, OMA.a267812_val,
    OMA.a267812_val]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a267812.main := by
  have v2 : a 2 = 27 := by rw [OMA.a267812_val 0]; norm_num
  have v3 : a 3 = 119 := by rw [OMA.a267812_val 1]; norm_num
  have v4 : a 4 = 495 := by rw [OMA.a267812_val 2]; norm_num
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h := OMA.a267812_rec m
    have s1 : m + 5 - 1 = m + 4 := by omega
    have s2 : m + 5 - 2 = m + 3 := by omega
    have s3 : m + 5 - 3 = m + 2 := by omega
    rw [s1, s2, s3, h]
    push_cast
    ring
  · have h7 : (7 : ℚ⟦X⟧) = C (7 : ℚ) := (map_ofNat C 7).symm
    have h14 : (14 : ℚ⟦X⟧) = C (14 : ℚ) := (map_ofNat C 14).symm
    have h8 : (8 : ℚ⟦X⟧) = C (8 : ℚ) := (map_ofNat C 8).symm
    have h6 : (6 : ℚ⟦X⟧) = C (6 : ℚ) := (map_ofNat C 6).symm
    have h34 : (34 : ℚ⟦X⟧) = C (34 : ℚ) := (map_ofNat C 34).symm
    have h64 : (64 : ℚ⟦X⟧) = C (64 : ℚ) := (map_ofNat C 64).symm
    have h32 : (32 : ℚ⟦X⟧) = C (32 : ℚ) := (map_ofNat C 32).symm
    have e1 : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X) * (1 - 4 * X)) =
        PowerSeries.mk (fun n => (a n : ℚ)) - (7 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 1)
          + (14 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 2)
          - (8 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 3) := by ring
    have e2 : (1 - 6 * X + 34 * X ^ 2 - 64 * X ^ 3 + 32 * X ^ 4 : ℚ⟦X⟧) =
        1 * X ^ 0 - (6 : ℚ⟦X⟧) * (1 * X ^ 1) + (34 : ℚ⟦X⟧) * (1 * X ^ 2)
          - (64 : ℚ⟦X⟧) * (1 * X ^ 3) + (32 : ℚ⟦X⟧) * (1 * X ^ 4) := by ring
    rw [e1, e2, h7, h14, h8, h6, h34, h64, h32]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
    match n with
    | 0 => simp [OMA.a267812_a0]
    | 1 => simp [OMA.a267812_a0, OMA.a267812_a1]; norm_num
    | 2 => simp [OMA.a267812_a0, OMA.a267812_a1, v2]; norm_num
    | 3 => simp [OMA.a267812_a0, OMA.a267812_a1, v2, v3]; norm_num
    | 4 => simp [OMA.a267812_a1, v2, v3, v4]; norm_num
    | (m + 5) =>
      have h := OMA.a267812_rec m
      have hq : (a (m + 5) : ℚ) = 7 * a (m + 4) - 14 * a (m + 3) + 8 * a (m + 2) := by
        exact_mod_cast h
      have s1 : m + 5 - 1 = m + 4 := by omega
      have s2 : m + 5 - 2 = m + 3 := by omega
      have s3 : m + 5 - 3 = m + 2 := by omega
      have c1 : (1 : ℕ) ≤ m + 5 := by omega
      have c2 : (2 : ℕ) ≤ m + 5 := by omega
      have c3 : (3 : ℕ) ≤ m + 5 := by omega
      have c4 : (4 : ℕ) ≤ m + 5 := by omega
      have t0 : ¬ (m + 5 = 0) := by omega
      have t1 : ¬ (m + 4 = 0) := by omega
      have t2 : ¬ (m + 3 = 0) := by omega
      have t3 : ¬ (m + 2 = 0) := by omega
      have t4 : ¬ (m + 5 - 4 = 0) := by omega
      simp only [s1, s2, s3, c1, c2, c3, c4, if_true, zero_le, t0, t1, t2, t3, t4, if_false,
        Nat.sub_zero]
      rw [hq]; ring
