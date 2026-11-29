import OMAStatements.S_oeis_a340445
import Mathlib

/-!
# A340445 is A230059 shifted by one

Partitions of n + 6 into 3 parts split by the smallest part x: those with x >= 3 correspond to
partitions of n (subtract 2 from each part), and those with x = 1 or x = 2 number n + 3. So
a(n + 6) = a(n) + n + 3 for n >= 1, which forces the recurrence with characteristic polynomial
(1 - x)(1 - x^2)(1 - x^3). Comparing coefficients identifies the shifted sequence with the
Broadhurst-Kreimer generating function.
-/

namespace OMA.P_oeis_a340445

open OMA.S_oeis_a340445

theorem a_zero : a 0 = 0 := by decide
theorem a_one : a 1 = 0 := by decide
theorem a_two : a 2 = 0 := by decide
theorem a_three : a 3 = 0 := by decide
theorem a_four : a 4 = 1 := by decide
theorem a_five : a 5 = 2 := by decide
theorem a_six : a 6 = 2 := by decide


/-- The set counted by `a`. -/
def S (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun t : ℕ × ℕ × ℕ =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n ∧ ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2))

theorem a_eq (n : ℕ) : a n = (S n).card := rfl

theorem step (n : ℕ) (hn : 1 ≤ n) : a (n + 6) = a n + (n + 3) := by
  rw [a_eq, a_eq, ← Finset.card_filter_add_card_filter_not (s := S (n + 6))
    (fun t : ℕ × ℕ × ℕ => 3 ≤ t.1)]
  have h1 : ((S (n + 6)).filter (fun t : ℕ × ℕ × ℕ => 3 ≤ t.1)).card = (S n).card := by
    apply Finset.card_bij' (fun t _ => (t.1 - 2, t.2.1 - 2, t.2.2 - 2))
      (fun t _ => (t.1 + 2, t.2.1 + 2, t.2.2 + 2))
    all_goals
      rintro ⟨x, y, z⟩ h
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq, and_true, true_and] at h ⊢
      all_goals omega
  rw [h1, ← Finset.card_filter_add_card_filter_not
    (s := (S (n + 6)).filter (fun t : ℕ × ℕ × ℕ => ¬ 3 ≤ t.1)) (fun t : ℕ × ℕ × ℕ => t.1 = 1),
    Finset.filter_filter, Finset.filter_filter]
  have h2 : ((S (n + 6)).filter (fun t : ℕ × ℕ × ℕ => ¬ 3 ≤ t.1 ∧ t.1 = 1)).card
      = (Finset.Icc 1 ((n + 5) / 2)).card := by
    apply Finset.card_bij' (fun t _ => t.2.1) (fun y _ => (1, y, n + 5 - y))
    all_goals first
      | (rintro ⟨x, y, z⟩ h
         simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq, and_true, true_and]
           at h ⊢
         all_goals omega)
      | (intro y h
         simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq, and_true, true_and]
           at h ⊢
         all_goals omega)
  have h3 : ((S (n + 6)).filter (fun t : ℕ × ℕ × ℕ => ¬ 3 ≤ t.1 ∧ ¬ t.1 = 1)).card
      = (Finset.Icc 2 ((n + 4) / 2)).card := by
    apply Finset.card_bij' (fun t _ => t.2.1) (fun y _ => (2, y, n + 4 - y))
    all_goals first
      | (rintro ⟨x, y, z⟩ h
         simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq, and_true, true_and]
           at h ⊢
         all_goals omega)
      | (intro y h
         simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq, and_true, true_and]
           at h ⊢
         all_goals omega)
  rw [h2, h3, Nat.card_Icc, Nat.card_Icc]
  omega


theorem rec (j : ℕ) : a (j + 7) + a (j + 3) + a (j + 2) = a (j + 6) + a (j + 5) + a (j + 1) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j < 6
    · have e7 := step 1 (by norm_num)
      have e8 := step 2 (by norm_num)
      have e9 := step 3 (by norm_num)
      have e10 := step 4 (by norm_num)
      have e11 := step 5 (by norm_num)
      have e12 := step 6 (by norm_num)
      rw [a_one] at e7
      rw [a_two] at e8
      rw [a_three] at e9
      rw [a_four] at e10
      rw [a_five] at e11
      rw [a_six] at e12
      norm_num at e7 e8 e9 e10 e11 e12
      interval_cases j <;> simp only [Nat.reduceAdd, a_one, a_two, a_three, a_four, a_five, a_six,
        e7, e8, e9, e10, e11, e12]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 6 := ⟨j - 6, by omega⟩
      have h := ih i (by omega)
      have s1 := step (i + 7) (by omega)
      have s2 := step (i + 3) (by omega)
      have s3 := step (i + 2) (by omega)
      have s4 := step (i + 6) (by omega)
      have s5 := step (i + 5) (by omega)
      have s6 := step (i + 1) (by omega)
      simp only [add_assoc, Nat.reduceAdd] at s1 s2 s3 s4 s5 s6 h ⊢
      omega

/-- The shifted sequence `c m = a (m - 1)`, `c 0 = 0`. -/
def c (m : ℕ) : ℚ := if m = 0 then 0 else (a (m - 1) : ℚ)

theorem coeff_id (m : ℕ) :
    c m - (if 1 ≤ m then c (m - 1) else 0) - (if 2 ≤ m then c (m - 2) else 0)
      + (if 4 ≤ m then c (m - 4) else 0) + (if 5 ≤ m then c (m - 5) else 0)
      - (if 6 ≤ m then c (m - 6) else 0)
      = (if m = 5 then 1 else 0) + (if m = 6 then 1 else 0) - (if m = 7 then 1 else 0) := by
  by_cases hm : m < 8
  · interval_cases m <;> simp [c, a_zero, a_one, a_two, a_three, a_four, a_five, a_six] <;> norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
    have h := rec k
    have h' : ((a (k + 7) : ℕ) : ℚ) + a (k + 3) + a (k + 2) = a (k + 6) + a (k + 5) + a (k + 1) := by
      exact_mod_cast h
    simp only [c, show k + 8 - 1 = k + 7 by omega, show k + 8 - 2 = k + 6 by omega,
      show k + 8 - 4 = k + 4 by omega, show k + 8 - 5 = k + 3 by omega,
      show k + 8 - 6 = k + 2 by omega, show k + 7 - 1 = k + 6 by omega,
      show k + 6 - 1 = k + 5 by omega, show k + 4 - 1 = k + 3 by omega,
      show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega]
    simp only [show ¬ (k + 8 = 0) by omega, show ¬ (k + 7 = 0) by omega, show ¬ (k + 6 = 0) by omega,
      show ¬ (k + 4 = 0) by omega, show ¬ (k + 3 = 0) by omega, show ¬ (k + 2 = 0) by omega,
      show 1 ≤ k + 8 by omega, show 2 ≤ k + 8 by omega, show 4 ≤ k + 8 by omega,
      show 5 ≤ k + 8 by omega, show 6 ≤ k + 8 by omega, show ¬ (k + 8 = 5) by omega,
      show ¬ (k + 8 = 6) by omega, show ¬ (k + 8 = 7) by omega, if_true, if_false]
    linarith

theorem gf : PowerSeries.mk c = bkGF := by
  unfold bkGF
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  have hD : ((1 : PowerSeries ℚ) - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)
      = 1 - PowerSeries.X ^ 1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 4 + PowerSeries.X ^ 5
        - PowerSeries.X ^ 6 := by ring
  have hN : (PowerSeries.X : PowerSeries ℚ) ^ 5 * (1 + PowerSeries.X - PowerSeries.X ^ 2)
      = PowerSeries.X ^ 5 + PowerSeries.X ^ 6 - PowerSeries.X ^ 7 := by ring
  rw [hD, hN]
  ext m
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  exact coeff_id m

end OMA.P_oeis_a340445

theorem OMA.solution : type_of% @OMA.S_oeis_a340445.main := by
  intro n
  rw [OMA.S_oeis_a340445.A230059, ← OMA.P_oeis_a340445.gf, PowerSeries.coeff_mk]
  simp [OMA.P_oeis_a340445.c]
