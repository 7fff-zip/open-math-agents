import OMAStatements.S_oeis_a267359
import Mathlib

open OMA.S_oeis_a267359 PowerSeries

theorem OMA.a267359_rule : ∀ l c r : Bool,
    ruleOut 125 l c r = (!r || (c && !l) || (!c && l)) := by decide

/-- Even rows are ON at `-(t - 6)` and on `-t .. -(t - 4)` (nonpositive positions only); odd rows
are OFF on `-(t - 2) .. -(t - 4)` and at `-t` (negative positions only). -/
theorem OMA.a267359_pat (t : ℕ) : ∀ i : ℤ, cell 125 t i =
    decide ((t % 2 = 0 ∧ i ≤ 0 ∧ (-i = (t : ℤ) - 6 ∨ ((t : ℤ) - 4 ≤ -i ∧ -i ≤ (t : ℤ)))) ∨
      (t % 2 = 1 ∧ ¬ (i ≤ -1 ∧ (((t : ℤ) - 4 ≤ -i ∧ -i ≤ (t : ℤ) - 2) ∨ -i = (t : ℤ))))) := by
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
    show ruleOut 125 (cell 125 t (i - 1)) (cell 125 t i) (cell 125 t (i + 1)) = _
    rw [OMA.a267359_rule, ih, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, not_not]
    push_cast
    omega

theorem OMA.a267359_geom (m : ℕ) : 9 * ∑ j ∈ Finset.range m, (10 : ℤ) ^ j = 10 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

theorem OMA.a267359_full (n : ℕ) :
    9 * ∑ j ∈ Finset.range (2 * n + 1), (10 : ℤ) ^ (2 * n - j) = 10 ^ (2 * n + 1) - 1 := by
  rw [← OMA.a267359_geom (2 * n + 1), ← Finset.sum_range_reflect]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  congr 1
  omega

/-- Even rows from 6 on read `1111101` followed by zeros. -/
theorem OMA.a267359_even (s : ℕ) : a (2 * s + 6) = 1111101 * 10 ^ (4 * s + 6) := by
  unfold a
  have h : ∀ j ∈ Finset.range (2 * (2 * s + 6) + 1),
      (if cell 125 (2 * s + 6) ((j : ℤ) - ((2 * s + 6 : ℕ) : ℤ)) then
        (10 : ℤ) ^ (2 * (2 * s + 6) - j) else 0) =
        (if j = 0 then (10 : ℤ) ^ (4 * s + 12) else 0) + (if j = 1 then (10 : ℤ) ^ (4 * s + 11) else 0)
          + (if j = 2 then (10 : ℤ) ^ (4 * s + 10) else 0) + (if j = 3 then (10 : ℤ) ^ (4 * s + 9) else 0)
          + (if j = 4 then (10 : ℤ) ^ (4 * s + 8) else 0) + (if j = 6 then (10 : ℤ) ^ (4 * s + 6) else 0) := by
    intro j _
    rw [OMA.a267359_pat]
    simp only [decide_eq_true_eq]
    split_ifs <;> first
      | omega
      | (simp only [add_zero, zero_add]; congr 1; omega)
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs <;> first
    | omega
    | ring

/-- Odd rows from 5 on read `0100011...1`. -/
theorem OMA.a267359_odd (s : ℕ) : 9 * a (2 * s + 5) = 9001 * 10 ^ (4 * s + 6) - 1 := by
  unfold a
  have h : ∀ j ∈ Finset.range (2 * (2 * s + 5) + 1),
      (if cell 125 (2 * s + 5) ((j : ℤ) - ((2 * s + 5 : ℕ) : ℤ)) then
        (10 : ℤ) ^ (2 * (2 * s + 5) - j) else 0) =
        (10 : ℤ) ^ (2 * (2 * s + 5) - j) -
        ((if j = 0 then (10 : ℤ) ^ (4 * s + 10) else 0) + (if j = 2 then (10 : ℤ) ^ (4 * s + 8) else 0)
          + (if j = 3 then (10 : ℤ) ^ (4 * s + 7) else 0) + (if j = 4 then (10 : ℤ) ^ (4 * s + 6) else 0)) := by
    intro j _
    apply eq_sub_of_add_eq
    rw [OMA.a267359_pat]
    simp only [decide_eq_true_eq]
    split_ifs <;> first
      | omega
      | (simp only [add_zero, zero_add]; done)
      | (simp only [add_zero, zero_add]; congr 1; omega)
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, mul_sub, OMA.a267359_full]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs <;> first
    | omega
    | ring

theorem OMA.a267359_small : a 0 = 1 ∧ a 1 = 11 ∧ a 2 = 11100 ∧ a 3 = 101111 ∧ a 4 = 111110000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold a
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, OMA.a267359_pat]
    simp

theorem OMA.a267359_rec (m : ℕ) : a (m + 9) = 10001 * a (m + 7) - 10000 * a (m + 5) := by
  rcases Nat.even_or_odd' m with ⟨s, hs | hs⟩
  · subst hs
    have h1 := OMA.a267359_odd (s + 2)
    have h2 := OMA.a267359_odd (s + 1)
    have h3 := OMA.a267359_odd s
    rw [show 2 * (s + 2) + 5 = 2 * s + 9 by ring, show 4 * (s + 2) + 6 = (4 * s + 6) + 8 by ring,
      pow_add] at h1
    rw [show 2 * (s + 1) + 5 = 2 * s + 7 by ring, show 4 * (s + 1) + 6 = (4 * s + 6) + 4 by ring,
      pow_add] at h2
    linarith
  · subst hs
    have h1 := OMA.a267359_even (s + 2)
    have h2 := OMA.a267359_even (s + 1)
    have h3 := OMA.a267359_even s
    rw [show 2 * (s + 2) + 6 = 2 * s + 1 + 9 by ring, show 4 * (s + 2) + 6 = (4 * s + 6) + 8 by ring,
      pow_add] at h1
    rw [show 2 * (s + 1) + 6 = 2 * s + 1 + 7 by ring, show 4 * (s + 1) + 6 = (4 * s + 6) + 4 by ring,
      pow_add] at h2
    rw [show 2 * s + 6 = 2 * s + 1 + 5 by ring] at h3
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a267359.main := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := OMA.a267359_small
  have v5 : a 5 = 1000111111 := by have := OMA.a267359_odd 0; norm_num at this; omega
  have v6 : a 6 = 1111101000000 := by have := OMA.a267359_even 0; norm_num at this; omega
  have v7 : a 7 = 10001111111111 := by have := OMA.a267359_odd 1; norm_num at this; omega
  have v8 : a 8 = 11111010000000000 := by have := OMA.a267359_even 1; norm_num at this; omega
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have h := OMA.a267359_rec m
    have s2 : m + 9 - 2 = m + 7 := by omega
    have s4 : m + 9 - 4 = m + 5 := by omega
    rw [s2, s4, h]
    push_cast
    ring
  · have k1 : (10001 : ℚ⟦X⟧) = C (10001 : ℚ) := (map_ofNat C 10001).symm
    have k2 : (10000 : ℚ⟦X⟧) = C (10000 : ℚ) := (map_ofNat C 10000).symm
    have k3 : (11 : ℚ⟦X⟧) = C (11 : ℚ) := (map_ofNat C 11).symm
    have k4 : (1099 : ℚ⟦X⟧) = C (1099 : ℚ) := (map_ofNat C 1099).symm
    have k5 : (8900 : ℚ⟦X⟧) = C (8900 : ℚ) := (map_ofNat C 8900).symm
    have k6 : (108900 : ℚ⟦X⟧) = C (108900 : ℚ) := (map_ofNat C 108900).symm
    have k7 : (10990000 : ℚ⟦X⟧) = C (10990000 : ℚ) := (map_ofNat C 10990000).symm
    have k8 : (890000 : ℚ⟦X⟧) = C (890000 : ℚ) := (map_ofNat C 890000).symm
    have k9 : (11000000 : ℚ⟦X⟧) = C (11000000 : ℚ) := (map_ofNat C 11000000).symm
    have k10 : (1000000 : ℚ⟦X⟧) = C (1000000 : ℚ) := (map_ofNat C 1000000).symm
    have e1 : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X)) =
        PowerSeries.mk (fun n => (a n : ℚ))
          - (10001 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 2)
          + (10000 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 4) := by ring
    have e2 : (1 + 11 * X + 1099 * X ^ 2 - 8900 * X ^ 3 + 108900 * X ^ 4 - 10990000 * X ^ 5
        + 890000 * X ^ 6 + 11000000 * X ^ 7 - 1000000 * X ^ 8 : ℚ⟦X⟧) =
        1 * X ^ 0 + (11 : ℚ⟦X⟧) * (1 * X ^ 1) + (1099 : ℚ⟦X⟧) * (1 * X ^ 2)
          - (8900 : ℚ⟦X⟧) * (1 * X ^ 3) + (108900 : ℚ⟦X⟧) * (1 * X ^ 4)
          - (10990000 : ℚ⟦X⟧) * (1 * X ^ 5) + (890000 : ℚ⟦X⟧) * (1 * X ^ 6)
          + (11000000 : ℚ⟦X⟧) * (1 * X ^ 7) - (1000000 : ℚ⟦X⟧) * (1 * X ^ 8) := by ring
    rw [e1, e2, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
    match n with
    | 0 => simp [v0]
    | 1 => simp [v1]
    | 2 => simp [v0, v2] <;> norm_num
    | 3 => simp [v1, v3] <;> norm_num
    | 4 => simp [v0, v2, v4] <;> norm_num
    | 5 => simp [v1, v3, v5] <;> norm_num
    | 6 => simp [v2, v4, v6] <;> norm_num
    | 7 => simp [v3, v5, v7] <;> norm_num
    | 8 => simp [v4, v6, v8] <;> norm_num
    | (m + 9) =>
      have h := OMA.a267359_rec m
      have hq : (a (m + 9) : ℚ) = 10001 * a (m + 7) - 10000 * a (m + 5) := by exact_mod_cast h
      have s2 : m + 9 - 2 = m + 7 := by omega
      have s4 : m + 9 - 4 = m + 5 := by omega
      have c1' : (1 : ℕ) ≤ m + 9 := by omega
      have c2' : (2 : ℕ) ≤ m + 9 := by omega
      have c3' : (3 : ℕ) ≤ m + 9 := by omega
      have c4' : (4 : ℕ) ≤ m + 9 := by omega
      have c5' : (5 : ℕ) ≤ m + 9 := by omega
      have c6' : (6 : ℕ) ≤ m + 9 := by omega
      have c7' : (7 : ℕ) ≤ m + 9 := by omega
      have c8' : (8 : ℕ) ≤ m + 9 := by omega
      have t0 : ¬ (m + 9 = 0) := by omega
      have t1 : ¬ (m + 9 - 1 = 0) := by omega
      have t2 : ¬ (m + 7 = 0) := by omega
      have t3 : ¬ (m + 9 - 3 = 0) := by omega
      have t4 : ¬ (m + 5 = 0) := by omega
      have t5 : ¬ (m + 9 - 5 = 0) := by omega
      have t6 : ¬ (m + 9 - 6 = 0) := by omega
      have t7 : ¬ (m + 9 - 7 = 0) := by omega
      have t8 : ¬ (m + 9 - 8 = 0) := by omega
      simp only [s2, s4, c1', c2', c3', c4', c5', c6', c7', c8', if_true, zero_le,
        t0, t1, t2, t3, t4, t5, t6, t7, t8, if_false, Nat.sub_zero]
      rw [hq]; ring
