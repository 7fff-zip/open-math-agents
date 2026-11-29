import OMAStatements.S_mo_90473
import Mathlib

namespace OMA.P90473

open OMA.S_mo_90473

/-- The sign character of ZMod 2. -/
noncomputable def sg : AddChar (ZMod 2) ℝ where
  toFun a := (-1 : ℝ) ^ a.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rw [ZMod.val_add, ← pow_add]
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    interval_cases a.val <;> interval_cases b.val <;> norm_num

theorem sg_apply (a : ZMod 2) : sg a = (-1 : ℝ) ^ a.val := rfl

theorem sg_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sg (∑ i ∈ s, f i) = ∏ i ∈ s, sg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem chi_eq {n : ℕ} (x y : Fin n → ZMod 2) :
    (-1 : ℝ) ^ (ip x y).val = ∏ i, sg (x i * y i) := by
  rw [← sg_apply, ip, sg_sum]

theorem factor (b c : ZMod 2) :
    ∑ a : ZMod 2, sg (a * b) * sg (a * c) = if b = c then 2 else 0 := by
  simp only [sg_apply]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl, Finset.sum_pair (by decide)]
  have h01 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have hv : (1 : ZMod 2).val = 1 := rfl
  obtain rfl | rfl := h01 b
  all_goals obtain rfl | rfl := h01 c
  all_goals norm_num [hv]

theorem orth {n : ℕ} (y z : Fin n → ZMod 2) :
    ∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (ip x y).val * (-1 : ℝ) ^ (ip x z).val =
      if y = z then (2 : ℝ) ^ n else 0 := by
  simp_rw [chi_eq, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => sg (a * y i) * sg (a * z i))]
  simp_rw [factor]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ z i := by
      by_contra hc; exact h (funext fun i => not_not.mp fun hi => hc ⟨i, hi⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem sq_bound {n : ℕ} (A B : Finset (Fin n → ZMod 2)) :
    (∑ x ∈ A, ∑ y ∈ B, (-1 : ℝ) ^ (ip x y).val) ^ 2 ≤
      (A.card : ℝ) * ((B.card : ℝ) * 2 ^ n) := by
  set g : (Fin n → ZMod 2) → ℝ := fun x => ∑ y ∈ B, (-1 : ℝ) ^ (ip x y).val with hg
  have h1 : (∑ x ∈ A, g x) ^ 2 ≤ (A.card : ℝ) * ∑ x ∈ A, g x ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h2 : ∑ x ∈ A, g x ^ 2 ≤ ∑ x, g x ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun _ _ _ => sq_nonneg _)
  have h3 : ∑ x, g x ^ 2 = (B.card : ℝ) * 2 ^ n := by
    simp_rw [hg, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm]
    rw [Finset.sum_congr rfl fun y hy => by rw [Finset.sum_congr rfl fun j _ => orth y j,
      Finset.sum_ite_eq, if_pos hy]]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hA : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  calc (∑ x ∈ A, g x) ^ 2 ≤ (A.card : ℝ) * ∑ x ∈ A, g x ^ 2 := h1
    _ ≤ (A.card : ℝ) * ∑ x, g x ^ 2 := mul_le_mul_of_nonneg_left h2 hA
    _ = _ := by rw [h3]

end OMA.P90473

theorem OMA.solution : type_of% @OMA.S_mo_90473.main := by
  intro n ε hε A B hAB
  have hpos : (0 : ℝ) < 2 ^ n / ε ^ 2 := by positivity
  have hab : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := lt_of_lt_of_le hpos hAB
  have h2 : (2 : ℝ) ^ n ≤ (A.card : ℝ) * (B.card : ℝ) * ε ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hAB; exact hAB
  set S := ∑ x ∈ A, ∑ y ∈ B, (-1 : ℝ) ^ (OMA.S_mo_90473.ip x y).val with hS
  have hsq := OMA.P90473.sq_bound A B
  rw [← hS] at hsq
  have hb : OMA.S_mo_90473.bias A B = S / ((A.card : ℝ) * (B.card : ℝ)) := rfl
  rw [hb, div_le_iff₀ hab]
  set m := (A.card : ℝ) * (B.card : ℝ)
  have hsq' : S ^ 2 ≤ m * 2 ^ n := by rw [← mul_assoc] at hsq; exact hsq
  have : S ^ 2 ≤ (ε * m) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (S - ε * m), mul_pos hε hab]
