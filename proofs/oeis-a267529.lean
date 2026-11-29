import OMAStatements.S_oeis_a267529
import Mathlib

open OMA.S_oeis_a267529 PowerSeries

theorem OMA.a267529_rule : ∀ l c r : Bool,
    ruleOut 141 l c r = ((l && c && r) || (!l && (c || !r))) := by decide

/-- Row `t + 1`: OFF at the odd positions of `-(t+1)..1` and at `-(t+1)`, `-t` when these are `≤ -2`. -/
theorem OMA.a267529_pat (t : ℕ) : ∀ i : ℤ, cell 141 (t + 1) i =
    decide (¬ ((-((t : ℤ) + 1) ≤ i ∧ i ≤ 1 ∧ i % 2 = 1) ∨
      ((i = -((t : ℤ) + 1) ∨ i = -(t : ℤ)) ∧ i ≤ -2))) := by
  induction t with
  | zero =>
    intro i
    show ruleOut 141 (cell 141 0 (i - 1)) (cell 141 0 i) (cell 141 0 (i + 1)) = _
    rw [OMA.a267529_rule]
    show ((decide (i - 1 = 0) && decide (i = 0) && decide (i + 1 = 0)) ||
      (!decide (i - 1 = 0) && (decide (i = 0) || !decide (i + 1 = 0)))) = _
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    push_cast
    omega
  | succ t ih =>
    intro i
    show ruleOut 141 (cell 141 (t + 1) (i - 1)) (cell 141 (t + 1) i) (cell 141 (t + 1) (i + 1)) = _
    rw [OMA.a267529_rule, ih, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, not_not]
    push_cast
    omega

theorem OMA.a267529_ite_or (b c : Bool) (x : ℤ) (h : (b && c) = false) :
    (if (b || c) = true then x else 0) = (if b = true then x else 0) + (if c = true then x else 0) := by
  cases b <;> cases c <;> simp at h ⊢

theorem OMA.a267529_ite_andnot (b c : Bool) (x : ℤ) (h : c = true → b = true) :
    (if (b && !c) = true then x else 0) = (if b = true then x else 0) - (if c = true then x else 0) := by
  cases b <;> cases c <;> simp at h ⊢

theorem OMA.a267529_cnt (t : ℕ) : (onCount 141 t : ℤ) =
    ∑ j ∈ Finset.range (2 * t + 1), if cell 141 t ((j : ℤ) - t) then (1 : ℤ) else 0 := by
  unfold onCount
  push_cast
  rfl

/-- Peeling the two end cells of row `n + 1`. -/
theorem OMA.a267529_peel (n : ℕ) : (onCount 141 (n + 1) : ℤ) =
    (if cell 141 (n + 1) (-((n : ℤ) + 1)) then (1 : ℤ) else 0)
      + (∑ j ∈ Finset.range (2 * n + 1), if cell 141 (n + 1) ((j : ℤ) - n) then (1 : ℤ) else 0)
      + (if cell 141 (n + 1) ((n : ℤ) + 1) then (1 : ℤ) else 0) := by
  rw [OMA.a267529_cnt]
  rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, Finset.sum_range_succ,
    Finset.sum_range_succ']
  have e0 : (((0 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) = -((n : ℤ) + 1) := by push_cast; ring
  have e1 : (((2 * n + 1 + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := by push_cast; ring
  rw [e0, e1]
  have h : ∀ j ∈ Finset.range (2 * n + 1),
      (if cell 141 (n + 1) (((j + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) then (1 : ℤ) else 0) =
      (if cell 141 (n + 1) ((j : ℤ) - n) then (1 : ℤ) else 0) := by
    intro j _
    have p1 : (((j + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) = (j : ℤ) - n := by push_cast; ring
    rw [p1]
  rw [Finset.sum_congr rfl h]
  ring

/-- Row-to-row recurrence for the number of ON cells. -/
theorem OMA.a267529_step (s : ℕ) : (onCount 141 (s + 2) : ℤ) =
    onCount 141 (s + 1) + (if (s + 1) % 2 = 1 ∧ 3 ≤ s + 1 then 1 else 0) + 1 := by
  rw [OMA.a267529_peel (s + 1)]
  have hL : cell 141 (s + 1 + 1) (-(((s + 1 : ℕ) : ℤ) + 1)) = false := by
    rw [OMA.a267529_pat, decide_eq_false_iff_not, not_not]
    exact Or.inr ⟨Or.inl rfl, by omega⟩
  have hR : cell 141 (s + 1 + 1) ((((s + 1 : ℕ) : ℤ)) + 1) = true := by
    rw [OMA.a267529_pat, decide_eq_true_eq]
    omega
  rw [hL, hR]
  have hmid : ∀ j ∈ Finset.range (2 * (s + 1) + 1),
      (if cell 141 (s + 1 + 1) ((j : ℤ) - ((s + 1 : ℕ) : ℤ)) then (1 : ℤ) else 0) =
      (if cell 141 (s + 1) ((j : ℤ) - ((s + 1 : ℕ) : ℤ)) then (1 : ℤ) else 0) +
      (if decide (j = 1 ∧ (s + 1) % 2 = 1 ∧ 3 ≤ s + 1) = true then (1 : ℤ) else 0) := by
    intro j hj
    have hj' : j < 2 * (s + 1) + 1 := Finset.mem_range.mp hj
    have hb : cell 141 (s + 1 + 1) ((j : ℤ) - ((s + 1 : ℕ) : ℤ)) =
        (cell 141 (s + 1) ((j : ℤ) - ((s + 1 : ℕ) : ℤ)) ||
          decide (j = 1 ∧ (s + 1) % 2 = 1 ∧ 3 ≤ s + 1)) := by
      rw [OMA.a267529_pat, OMA.a267529_pat, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not]
      omega
    have hd : (cell 141 (s + 1) ((j : ℤ) - ((s + 1 : ℕ) : ℤ)) &&
          decide (j = 1 ∧ (s + 1) % 2 = 1 ∧ 3 ≤ s + 1)) = false := by
      rw [OMA.a267529_pat, Bool.and_eq_false_iff]
      simp only [decide_eq_false_iff_not, decide_eq_true_eq, not_not]
      omega
    rw [hb]
    exact OMA.a267529_ite_or _ _ _ hd
  rw [Finset.sum_congr rfl hmid, Finset.sum_add_distrib]
  have hsum : (∑ j ∈ Finset.range (2 * (s + 1) + 1),
      if decide (j = 1 ∧ (s + 1) % 2 = 1 ∧ 3 ≤ s + 1) = true then (1 : ℤ) else 0) =
      (if (s + 1) % 2 = 1 ∧ 3 ≤ s + 1 then 1 else 0) := by
    by_cases hp : (s + 1) % 2 = 1 ∧ 3 ≤ s + 1
    · have hm : 1 ∈ Finset.range (2 * (s + 1) + 1) := Finset.mem_range.mpr (by omega)
      simp [hp, Finset.sum_ite_eq', hm]
    · rw [if_neg hp]
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      simp only [decide_eq_true_eq]
      exact fun h => hp h.2
  rw [hsum, OMA.a267529_cnt (s + 1)]
  simp only [if_true, Bool.false_eq_true, if_false]
  ring

theorem OMA.a267529_c0 : (onCount 141 0 : ℤ) = 1 := by
  simp [onCount, cell]

theorem OMA.a267529_c1 : (onCount 141 1 : ℤ) = 1 := by
  rw [OMA.a267529_cnt]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, OMA.a267529_pat]
  simp

theorem OMA.a267529_succ (n : ℕ) : a (n + 1) = a n + onCount 141 (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ]

theorem OMA.a267529_rec (m : ℕ) : a (m + 5) = 2 * a (m + 4) - 2 * a (m + 2) + a (m + 1) := by
  have h5 := OMA.a267529_succ (m + 4)
  have h4 := OMA.a267529_succ (m + 3)
  have h3 := OMA.a267529_succ (m + 2)
  have h2 := OMA.a267529_succ (m + 1)
  have s3 := OMA.a267529_step (m + 3)
  have s1 := OMA.a267529_step (m + 1)
  rw [show m + 4 + 1 = m + 5 by ring] at h5
  rw [show m + 3 + 1 = m + 4 by ring] at h4
  rw [show m + 2 + 1 = m + 3 by ring] at h3
  rw [show m + 1 + 1 = m + 2 by ring] at h2
  rw [show m + 3 + 2 = m + 5 by ring, show m + 3 + 1 = m + 4 by ring] at s3
  rw [show m + 1 + 2 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring] at s1
  by_cases hm : m % 2 = 1
  · rw [if_pos ⟨by omega, by omega⟩] at s3
    rw [if_pos ⟨by omega, by omega⟩] at s1
    linarith
  · rw [if_neg (by omega)] at s3
    rw [if_neg (by omega)] at s1
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a267529.main := by
  have c2 : (onCount 141 2 : ℤ) = 2 := by
    have h := OMA.a267529_step 0
    rw [OMA.a267529_c1] at h
    rw [h]; norm_num
  have c3 : (onCount 141 3 : ℤ) = 3 := by
    have h := OMA.a267529_step 1
    rw [c2] at h
    rw [h]; norm_num
  have c4 : (onCount 141 4 : ℤ) = 5 := by
    have h := OMA.a267529_step 2
    rw [c3] at h
    rw [h]; norm_num
  have v0 : a 0 = 1 := by
    unfold a
    simp [OMA.a267529_c0]
  have v1 : a 1 = 2 := by rw [OMA.a267529_succ, v0, OMA.a267529_c1]; norm_num
  have v2 : a 2 = 4 := by rw [OMA.a267529_succ, v1, c2]; norm_num
  have v3 : a 3 = 7 := by rw [OMA.a267529_succ, v2, c3]; norm_num
  have v4 : a 4 = 12 := by rw [OMA.a267529_succ, v3, c4]; norm_num
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h := OMA.a267529_rec m
    have s1 : m + 5 - 1 = m + 4 := by omega
    have s3 : m + 5 - 3 = m + 2 := by omega
    have s4 : m + 5 - 4 = m + 1 := by omega
    rw [s1, s3, s4, h]
    push_cast
    ring
  · have k2 : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat C 2).symm
    have e1 : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) ^ 3 * (1 + X)) =
        PowerSeries.mk (fun n => (a n : ℚ))
          - (2 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 1)
          + (2 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 3)
          - PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 4 := by ring
    have e2 : (1 + X ^ 3 + X ^ 4 : ℚ⟦X⟧) = 1 * X ^ 0 + 1 * X ^ 3 + 1 * X ^ 4 := by ring
    rw [e1, e2, k2]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
    match n with
    | 0 => simp [v0]
    | 1 => simp [v0, v1] <;> norm_num
    | 2 => simp [v0, v1, v2] <;> norm_num
    | 3 => simp [v0, v1, v2, v3] <;> norm_num
    | 4 => simp [v0, v1, v2, v3, v4] <;> norm_num
    | (m + 5) =>
      have h := OMA.a267529_rec m
      have hq : (a (m + 5) : ℚ) = 2 * a (m + 4) - 2 * a (m + 2) + a (m + 1) := by
        exact_mod_cast h
      have s1 : m + 5 - 1 = m + 4 := by omega
      have s3 : m + 5 - 3 = m + 2 := by omega
      have s4 : m + 5 - 4 = m + 1 := by omega
      have c1 : (1 : ℕ) ≤ m + 5 := by omega
      have c3' : (3 : ℕ) ≤ m + 5 := by omega
      have c4' : (4 : ℕ) ≤ m + 5 := by omega
      have t0 : ¬ (m + 5 = 0) := by omega
      have t1 : ¬ (m + 4 = 0) := by omega
      have t2 : ¬ (m + 2 = 0) := by omega
      have t3 : ¬ (m + 1 = 0) := by omega
      simp only [s1, s3, s4, c1, c3', c4', if_true, zero_le, t0, t1, t2, t3, if_false,
        Nat.sub_zero]
      rw [hq]; ring
