import OMAStatements.S_oeis_a249916
import Mathlib

open OMA.S_oeis_a249916 PowerSeries

/-- Closed form by residue of the index modulo 6. -/
theorem OMA.a249916_closed : ∀ n : ℕ,
    (n % 6 = 0 ∧ a n = 2 * (n : ℤ) + 1) ∨ (n % 6 = 1 ∧ a n = 2 * (n : ℤ) - 1) ∨
    (n % 6 = 2 ∧ a n = 2 * (n : ℤ) + 1) ∨ (n % 6 = 3 ∧ a n = 2 * (n : ℤ) + 1) ∨
    (n % 6 = 4 ∧ a n = 2 * (n : ℤ) + 3) ∨ (n % 6 = 5 ∧ a n = 2 * (n : ℤ) + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [a]
    | 1, _ => simp [a]
    | 2, _ => simp [a]
    | (k + 3), ih =>
      have h := ih k (by omega)
      have e : a (k + 3) = 4 * ((k : ℤ) + 2) - a k := by rw [a]
      push_cast
      omega

theorem OMA.a249916_rec (m : ℕ) :
    a (m + 5) = 2 * a (m + 4) - a (m + 3) - a (m + 2) + 2 * a (m + 1) - a m := by
  have e3 : a (m + 3) = 4 * ((m : ℤ) + 2) - a m := by rw [a]
  have e4 : a (m + 1 + 3) = 4 * (((m + 1 : ℕ) : ℤ) + 2) - a (m + 1) := by rw [a]
  have e5 : a (m + 2 + 3) = 4 * (((m + 2 : ℕ) : ℤ) + 2) - a (m + 2) := by rw [a]
  have e4' : a (m + 4) = 4 * ((m : ℤ) + 3) - a (m + 1) := by
    rw [show m + 4 = m + 1 + 3 by ring, e4]; push_cast; ring
  have e5' : a (m + 5) = 4 * ((m : ℤ) + 4) - a (m + 2) := by
    rw [show m + 5 = m + 2 + 3 by ring, e5]; push_cast; ring
  rw [e5', e4', e3]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a249916.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simpa using OMA.a249916_rec m
  · have hP : ((1 - X) ^ 2 * (1 + X ^ 3) : PowerSeries ℤ) =
        1 - 2 * X + X ^ 2 + X ^ 3 - 2 * X ^ 4 + X ^ 5 := by ring
    rw [hP]
    have e1 : (PowerSeries.mk a) * (1 - 2 * X + X ^ 2 + X ^ 3 - 2 * X ^ 4 + X ^ 5) =
        PowerSeries.mk a - (PowerSeries.mk a * X ^ 1 + PowerSeries.mk a * X ^ 1)
          + PowerSeries.mk a * X ^ 2
          + PowerSeries.mk a * X ^ 3 - (PowerSeries.mk a * X ^ 4 + PowerSeries.mk a * X ^ 4)
          + PowerSeries.mk a * X ^ 5 := by ring
    have e2 : (1 - X + 4 * X ^ 2 - X ^ 3 + X ^ 4 : PowerSeries ℤ) =
        (1 : PowerSeries ℤ) * X ^ 0 - 1 * X ^ 1
          + (1 * X ^ 2 + 1 * X ^ 2 + 1 * X ^ 2 + 1 * X ^ 2) - 1 * X ^ 3 + 1 * X ^ 4 := by
      ring
    rw [e1, e2]
    ext n
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_one]
    match n with
    | 0 => simp [a]
    | 1 => simp [a]
    | 2 => simp [a]
    | 3 => simp [a]
    | 4 => simp [a]
    | (m + 5) =>
      have h := OMA.a249916_rec m
      have s1 : m + 5 - 1 = m + 4 := by omega
      have s2 : m + 5 - 2 = m + 3 := by omega
      have s3 : m + 5 - 3 = m + 2 := by omega
      have s4 : m + 5 - 4 = m + 1 := by omega
      have s5 : m + 5 - 5 = m := by omega
      simp only [s1, s2, s3, s4, s5]
      have c1 : (1 : ℕ) ≤ m + 5 := by omega
      have c2 : (2 : ℕ) ≤ m + 5 := by omega
      have c3 : (3 : ℕ) ≤ m + 5 := by omega
      have c4 : (4 : ℕ) ≤ m + 5 := by omega
      have c5 : (5 : ℕ) ≤ m + 5 := by omega
      have z0 : ¬ (m + 5 - 0 = 0) := by omega
      simp only [c1, c2, c3, c4, c5, if_true, zero_le]
      have t4 : ¬ (m + 4 = 0) := by omega
      have t3 : ¬ (m + 3 = 0) := by omega
      have t2 : ¬ (m + 2 = 0) := by omega
      have t1 : ¬ (m + 1 = 0) := by omega
      have t0 : ¬ (m + 5 = 0) := by omega
      simp only [t0, t1, t2, t3, t4, if_false, Nat.sub_zero]
      simp
      rw [h]; ring
  · intro m
    have key := OMA.a249916_closed
    by_cases h1 : m % 12 = 1 ∨ m % 12 = 11
    · rw [if_pos h1]
      rcases h1 with h1 | h1
      · have hS : {n : ℕ | a n = (m : ℤ)} = {(m - 1) / 2, (m + 1) / 2} := by
          ext n
          simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          have := key n
          omega
        rw [hS, Set.ncard_pair (by omega)]
      · have hS : {n : ℕ | a n = (m : ℤ)} = {(m - 3) / 2, (m - 1) / 2} := by
          ext n
          simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          have := key n
          omega
        rw [hS, Set.ncard_pair (by omega)]
    · rw [if_neg h1]
      by_cases h2 : m % 12 = 5 ∨ m % 12 = 7
      · rw [if_pos h2]
        have hS : {n : ℕ | a n = (m : ℤ)} = {(m - 1) / 2} := by
          ext n
          simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
          have := key n
          omega
        rw [hS, Set.ncard_singleton]
      · rw [if_neg h2]
        have hS : {n : ℕ | a n = (m : ℤ)} = ∅ := by
          ext n
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          have := key n
          omega
        rw [hS, Set.ncard_empty]
