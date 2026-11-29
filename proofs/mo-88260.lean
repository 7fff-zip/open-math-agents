import OMAStatements.S_mo_88260
import Mathlib

namespace OMA.P_mo_88260

/-- Scaled numerator: `pp s t = (s+t)! * padeNum s t`. -/
def pp (s t : ℕ) : ℤ := ∑ k ∈ Finset.range (s + 1), ((s.choose k : ℤ) * ((t + k).factorial : ℤ))

/-- Scaled denominator: `qq s t = (s+t)! * padeDen s t`. -/
def qq (s t : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (t + 1), ((-1) ^ (t + k) * (t.choose k : ℤ) * ((s + k).factorial : ℤ))

lemma pp_succ_left (s t : ℕ) : pp (s + 1) t = pp s (t + 1) + pp s t := by
  unfold pp
  have hA : ∑ k ∈ Finset.range (s + 1 + 1), ((s + 1).choose k : ℤ) * ((t + k).factorial : ℤ) =
      ∑ k ∈ Finset.range (s + 1), ((s.choose k : ℤ) * ((t + 1 + k).factorial : ℤ) +
        (s.choose (k + 1) : ℤ) * ((t + (k + 1)).factorial : ℤ)) + (t.factorial : ℤ) := by
    rw [Finset.sum_range_succ']
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      rw [Nat.choose_succ_succ, show t + 1 + k = t + (k + 1) by omega]
      push_cast; ring
    · simp
  have hB : ∑ k ∈ Finset.range (s + 1), (s.choose k : ℤ) * ((t + k).factorial : ℤ) =
      ∑ k ∈ Finset.range (s + 1), (s.choose (k + 1) : ℤ) * ((t + (k + 1)).factorial : ℤ) +
        (t.factorial : ℤ) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ
      (fun k => (s.choose (k + 1) : ℤ) * ((t + (k + 1)).factorial : ℤ)) s]
    simp [Nat.choose_succ_self]
  rw [hA, hB, Finset.sum_add_distrib]
  ring

lemma qq_succ_left (s t : ℕ) : qq (s + 1) t = qq s (t + 1) + qq s t := by
  unfold qq
  have e2 : ∀ k, (-1 : ℤ) ^ (t + 1 + (k + 1)) = (-1) ^ (t + k) := fun k => by
    rw [show t + 1 + (k + 1) = t + k + 2 by omega, pow_add]; norm_num
  have e3 : ∀ k, (-1 : ℤ) ^ (t + (k + 1)) = -(-1) ^ (t + k) := fun k => by
    rw [show t + (k + 1) = t + k + 1 by omega, pow_succ]; ring
  have hA : ∑ k ∈ Finset.range (t + 1 + 1), (-1 : ℤ) ^ (t + 1 + k) * ((t + 1).choose k : ℤ) *
        ((s + k).factorial : ℤ) =
      ∑ k ∈ Finset.range (t + 1), ((-1 : ℤ) ^ (t + k) * (t.choose k : ℤ) *
        ((s + 1 + k).factorial : ℤ) - (-1 : ℤ) ^ (t + (k + 1)) * (t.choose (k + 1) : ℤ) *
        ((s + (k + 1)).factorial : ℤ)) + (-1 : ℤ) ^ (t + 1) * (s.factorial : ℤ) := by
    rw [Finset.sum_range_succ']
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      rw [Nat.choose_succ_succ, show s + 1 + k = s + (k + 1) by omega, e2, e3]
      push_cast; ring
    · simp
  have hB : ∑ k ∈ Finset.range (t + 1), (-1 : ℤ) ^ (t + k) * (t.choose k : ℤ) *
        ((s + k).factorial : ℤ) =
      ∑ k ∈ Finset.range (t + 1), (-1 : ℤ) ^ (t + (k + 1)) * (t.choose (k + 1) : ℤ) *
        ((s + (k + 1)).factorial : ℤ) + (-1 : ℤ) ^ t * (s.factorial : ℤ) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ
      (fun k => (-1 : ℤ) ^ (t + (k + 1)) * (t.choose (k + 1) : ℤ) *
        ((s + (k + 1)).factorial : ℤ)) t]
    simp [Nat.choose_succ_self]
  rw [hA, hB, Finset.sum_sub_distrib]
  ring

lemma pp_succ_succ (s t : ℕ) :
    pp (s + 1) (t + 1) = (s + 1) * pp s (t + 1) + (t + 1) * pp (s + 1) t := by
  unfold pp
  have h1 : ∀ k ∈ Finset.range (s + 1 + 1), ((s + 1).choose k : ℤ) * ((t + 1 + k).factorial : ℤ)
      = (t + 1) * (((s + 1).choose k : ℤ) * ((t + k).factorial : ℤ)) +
        (k : ℤ) * ((s + 1).choose k : ℤ) * ((t + k).factorial : ℤ) := by
    intro k _
    rw [show t + 1 + k = (t + k) + 1 by omega, Nat.factorial_succ]
    push_cast; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_succ' (fun k => (k : ℤ) * ((s + 1).choose k : ℤ) * ((t + k).factorial : ℤ)),
    Finset.mul_sum]
  have h2 : ∀ k ∈ Finset.range (s + 1), ((k + 1 : ℕ) : ℤ) * ((s + 1).choose (k + 1) : ℤ) *
      ((t + (k + 1)).factorial : ℤ) = (s + 1) * ((s.choose k : ℤ) * ((t + 1 + k).factorial : ℤ)) := by
    intro k _
    have := Nat.add_one_mul_choose_eq s k
    have h' : ((s + 1 : ℕ) : ℤ) * (s.choose k : ℤ) = ((s + 1).choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) := by
      exact_mod_cast this
    rw [show t + 1 + k = t + (k + 1) by omega]
    push_cast at h' ⊢
    linear_combination ((t + (k + 1)).factorial : ℤ) * h'.symm
  rw [Finset.sum_congr rfl h2]
  simp only [Finset.mul_sum, Nat.cast_zero, zero_mul, add_zero]
  abel

lemma qq_succ_succ (s t : ℕ) :
    qq (s + 1) (t + 1) = (s + 1) * qq s (t + 1) + (t + 1) * qq (s + 1) t := by
  unfold qq
  have h1 : ∀ k ∈ Finset.range (t + 1 + 1), (-1 : ℤ) ^ (t + 1 + k) * ((t + 1).choose k : ℤ) *
      ((s + 1 + k).factorial : ℤ)
      = (s + 1) * ((-1 : ℤ) ^ (t + 1 + k) * ((t + 1).choose k : ℤ) * ((s + k).factorial : ℤ)) +
        (k : ℤ) * ((-1 : ℤ) ^ (t + 1 + k) * ((t + 1).choose k : ℤ) * ((s + k).factorial : ℤ)) := by
    intro k _
    rw [show s + 1 + k = (s + k) + 1 by omega, Nat.factorial_succ]
    push_cast; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_succ' (fun k => (k : ℤ) * ((-1 : ℤ) ^ (t + 1 + k) * ((t + 1).choose k : ℤ) *
      ((s + k).factorial : ℤ))),
    Finset.mul_sum (Finset.range (t + 1))]
  have h2 : ∀ k ∈ Finset.range (t + 1), ((k + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ (t + 1 + (k + 1)) *
      ((t + 1).choose (k + 1) : ℤ) * ((s + (k + 1)).factorial : ℤ)) =
      (t + 1) * ((-1 : ℤ) ^ (t + k) * (t.choose k : ℤ) * ((s + 1 + k).factorial : ℤ)) := by
    intro k _
    have := Nat.add_one_mul_choose_eq t k
    have h' : ((t + 1 : ℕ) : ℤ) * (t.choose k : ℤ) = ((t + 1).choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) := by
      exact_mod_cast this
    rw [show s + 1 + k = s + (k + 1) by omega,
      show t + 1 + (k + 1) = t + k + 2 by omega, pow_add]
    push_cast at h' ⊢
    linear_combination ((-1 : ℤ) ^ (t + k) * ((s + (k + 1)).factorial : ℤ)) * h'.symm
  rw [Finset.sum_congr rfl h2]
  simp only [Finset.mul_sum, Nat.cast_zero, zero_mul, add_zero]

end OMA.P_mo_88260
namespace OMA.P_mo_88260

lemma three_term {f : ℕ → ℕ → ℤ}
    (h1 : ∀ s t, f (s + 1) t = f s (t + 1) + f s t)
    (h2 : ∀ s t, f (s + 1) (t + 1) = (s + 1) * f s (t + 1) + (t + 1) * f (s + 1) t)
    (s t : ℕ) :
    ((t : ℤ) + 1) * f (s + 2) t = ((t : ℤ) + 1 - s) * f (s + 1) (t + 1) + ((s : ℤ) + 1) * f s (t + 2) := by
  have hR2 := h2 s t
  have hR1a := h1 s (t + 1)
  have hR1b := h1 (s + 1) t
  linear_combination ((t : ℤ) + 1) * hR1b - hR2 + ((s : ℤ) + 1) * hR1a

lemma pp_three (s t : ℕ) :
    ((t : ℤ) + 1) * pp (s + 2) t = ((t : ℤ) + 1 - s) * pp (s + 1) (t + 1) + ((s : ℤ) + 1) * pp s (t + 2) :=
  three_term pp_succ_left pp_succ_succ s t

lemma qq_three (s t : ℕ) :
    ((t : ℤ) + 1) * qq (s + 2) t = ((t : ℤ) + 1 - s) * qq (s + 1) (t + 1) + ((s : ℤ) + 1) * qq s (t + 2) :=
  three_term qq_succ_left qq_succ_succ s t

lemma pp_zero_succ (s : ℕ) : pp (s + 1) 0 = (s + 1) * pp s 0 + 1 := by
  unfold pp
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    have h := Nat.add_one_mul_choose_eq s k
    have h' : ((s + 1 : ℕ) : ℤ) * (s.choose k : ℤ) = ((s + 1).choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) := by
      exact_mod_cast h
    rw [zero_add, zero_add, Nat.factorial_succ]
    push_cast at h' ⊢
    linear_combination (-(k.factorial : ℤ)) * h'

lemma qq_one (s : ℕ) : qq s 1 = ((s + 1).factorial : ℤ) - s.factorial := by
  simp [qq, Finset.sum_range_succ]
  ring

lemma qq_zero (s : ℕ) : qq s 0 = s.factorial := by
  simp [qq]

/-- Adjacent entries on one antidiagonal. -/
lemma det1 (t : ℕ) : ∀ s : ℕ,
    pp (s + 1) t * qq s (t + 1) - pp s (t + 1) * qq (s + 1) t =
      (-1) ^ (t + 1) * (s.factorial : ℤ) * (t.factorial : ℤ) := by
  induction t with
  | zero =>
    intro s
    have hp1 := pp_succ_left s 0
    have hp0 := pp_zero_succ s
    rw [qq_one, qq_zero, Nat.factorial_succ]
    push_cast
    have : pp s (0 + 1) = pp (s + 1) 0 - pp s 0 := by linear_combination -hp1
    rw [this, hp0]
    ring
  | succ t ih =>
    intro s
    have hI := ih (s + 1)
    rw [show s + 1 + 1 = s + 2 from rfl] at hI
    have hp := pp_three s t
    have hq := qq_three s t
    rw [show t + 1 + 1 = t + 2 from rfl]
    have key : ((s : ℤ) + 1) * (pp (s + 1) (t + 1) * qq s (t + 2) -
        pp s (t + 2) * qq (s + 1) (t + 1)) =
        ((s : ℤ) + 1) * ((-1) ^ (t + 2) * (s.factorial : ℤ) * ((t + 1).factorial : ℤ)) := by
      have e : ((s : ℤ) + 1) * (pp (s + 1) (t + 1) * qq s (t + 2) -
          pp s (t + 2) * qq (s + 1) (t + 1)) =
          -(((t : ℤ) + 1) * (pp (s + 2) t * qq (s + 1) (t + 1) -
            pp (s + 1) (t + 1) * qq (s + 2) t)) := by
        linear_combination qq (s + 1) (t + 1) * hp - pp (s + 1) (t + 1) * hq
      rw [e, hI, Nat.factorial_succ, Nat.factorial_succ (t)]
      push_cast
      ring
    exact mul_left_cancel₀ (by positivity) key

/-- Entries two steps apart on one antidiagonal. -/
lemma det2 (s t : ℕ) :
    pp (s + 2) t * qq s (t + 2) - pp s (t + 2) * qq (s + 2) t =
      (-1) ^ t * (s.factorial : ℤ) * (t.factorial : ℤ) * ((t : ℤ) + 1 - s) := by
  have hp := pp_three s t
  have hq := qq_three s t
  have hD := det1 (t + 1) s
  have key : ((t : ℤ) + 1) * (pp (s + 2) t * qq s (t + 2) - pp s (t + 2) * qq (s + 2) t) =
      ((t : ℤ) + 1) * ((-1) ^ t * (s.factorial : ℤ) * (t.factorial : ℤ) * ((t : ℤ) + 1 - s)) := by
    have e : ((t : ℤ) + 1) * (pp (s + 2) t * qq s (t + 2) - pp s (t + 2) * qq (s + 2) t) =
        ((t : ℤ) + 1 - s) * (pp (s + 1) (t + 1) * qq s (t + 1 + 1) -
          pp s (t + 1 + 1) * qq (s + 1) (t + 1)) := by
      linear_combination qq s (t + 2) * hp - pp s (t + 2) * hq
    rw [e, hD, Nat.factorial_succ]
    push_cast
    ring
  exact mul_left_cancel₀ (by positivity) key

/-- Horizontal neighbours `(s, t)` and `(s + 1, t)`. -/
lemma detH (s t : ℕ) :
    pp (s + 1) t * qq s t - pp s t * qq (s + 1) t =
      (-1) ^ t * (s.factorial : ℤ) * (t.factorial : ℤ) := by
  have h1 := pp_succ_left s t
  have h2 := qq_succ_left s t
  have hD := det1 t s
  have e : pp (s + 1) t * qq s t - pp s t * qq (s + 1) t =
      -(pp (s + 1) t * qq s (t + 1) - pp s (t + 1) * qq (s + 1) t) := by
    linear_combination (-(pp (s + 1) t)) * h2 + qq (s + 1) t * h1
  rw [e, hD, pow_succ]
  ring

/-- Derangement numbers. -/
lemma qq0_rec (t : ℕ) : qq 0 (t + 2) = (t + 1) * (qq 0 (t + 1) + qq 0 t) := by
  have a := qq_succ_left 0 (t + 1)
  have b := qq_succ_succ 0 t
  have c := qq_succ_left 0 t
  simp only [zero_add, Nat.cast_zero] at a b c
  linear_combination b - a + ((t : ℤ) + 1) * c

lemma qq0_pos2 (t : ℕ) : 0 < qq 0 (t + 2) ∧ 0 < qq 0 (t + 3) := by
  induction t with
  | zero => simp [qq, Finset.sum_range_succ, Nat.choose, Nat.factorial]
  | succ t ih =>
    refine ⟨ih.2, ?_⟩
    have hr := qq0_rec (t + 2)
    rw [show t + 1 + 3 = t + 2 + 2 by omega, hr]
    have := ih.1
    have := ih.2
    positivity

lemma qq0_nonneg (t : ℕ) : 0 ≤ qq 0 t := by
  rcases t with _ | _ | t
  · simp [qq]
  · simp [qq, Finset.sum_range_succ]
  · exact (qq0_pos2 t).1.le

lemma qq_pos_succ (s : ℕ) : ∀ t, 0 < qq (s + 1) t := by
  induction s with
  | zero =>
    intro t
    induction t with
    | zero => rw [qq_zero]; positivity
    | succ t iht =>
      have h := qq_succ_succ 0 t
      have := qq0_nonneg (t + 1)
      rw [h]; push_cast; positivity
  | succ s ihs =>
    intro t
    induction t with
    | zero => rw [qq_zero]; positivity
    | succ t iht =>
      have h := qq_succ_succ (s + 1) t
      have := ihs (t + 1)
      rw [h]; push_cast; positivity

lemma qq_pos (s t : ℕ) (h : s ≠ 0 ∨ t ≠ 1) : 0 < qq s t := by
  rcases s with _ | s
  · rcases t with _ | _ | t
    · simp [qq]
    · simp at h
    · exact (qq0_pos2 t).1
  · exact qq_pos_succ s t

end OMA.P_mo_88260
namespace OMA.P_mo_88260

open OMA.S_mo_88260

lemma padeNum_eq (s t : ℕ) : padeNum s t = (pp s t : ℚ) / ((s + t).factorial : ℚ) := by
  unfold padeNum pp
  push_cast
  rw [Finset.sum_div, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hjs : j ≤ s := by omega
  rw [show s + 1 - 1 - j = s - j by omega, show s - (s - j) = j by omega,
    show s + t - (s - j) = t + j by omega, Nat.cast_choose ℚ hjs]
  have h1 : (j.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((s - j).factorial : ℚ) ≠ 0 := by positivity
  have h3 : ((s + t).factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma padeDen_eq (s t : ℕ) : padeDen s t = (qq s t : ℚ) / ((s + t).factorial : ℚ) := by
  unfold padeDen qq
  push_cast
  rw [Finset.sum_div, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hjt : j ≤ t := by omega
  rw [show t + 1 - 1 - j = t - j by omega, show t - (t - j) = j by omega,
    show s + t - (t - j) = s + j by omega, Nat.cast_choose ℚ hjt]
  have hs : ((-1 : ℚ)) ^ (t - j) = (-1) ^ (t + j) := by
    rw [show t + j = (t - j) + 2 * j by omega, pow_add, pow_mul]; norm_num
  rw [hs]
  have h1 : (j.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((t - j).factorial : ℚ) ≠ 0 := by positivity
  have h3 : ((s + t).factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma r_eq (s t : ℕ) : r s t = (pp s t : ℚ) / (qq s t : ℚ) := by
  unfold r
  rw [padeNum_eq, padeDen_eq, div_div_div_cancel_right₀ (by positivity)]

lemma r_lt_iff (a b c d : ℕ) (h1 : 0 < qq a b) (h2 : 0 < qq c d) :
    r a b < r c d ↔ pp a b * qq c d < pp c d * qq a b := by
  rw [r_eq, r_eq, div_lt_div_iff₀ (by exact_mod_cast h1) (by exact_mod_cast h2)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

lemma r_eq_iff (a b c d : ℕ) (h1 : 0 < qq a b) (h2 : 0 < qq c d) :
    r a b = r c d ↔ pp a b * qq c d = pp c d * qq a b := by
  rw [r_eq, r_eq, div_eq_div_iff (by exact_mod_cast h1.ne') (by exact_mod_cast h2.ne')]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

lemma qq_pos2 (s t : ℕ) : 0 < qq (s + 2) t := qq_pos _ _ (Or.inl (by omega))
lemma qq_pos2' (s t : ℕ) : 0 < qq s (t + 2) := qq_pos _ _ (Or.inr (by omega))

/-- Sign of the two-step determinant. -/
lemma det2_sign (s t : ℕ) :
    pp (s + 2) t * qq s (t + 2) - pp s (t + 2) * qq (s + 2) t =
      (-1) ^ t * ((s.factorial * t.factorial : ℕ) : ℤ) * ((t : ℤ) + 1 - s) := by
  rw [det2]; push_cast; ring

lemma two_lt (s t : ℕ) (h : (-1) ^ t * ((t : ℤ) + 1 - s) < 0) : r (s + 2) t < r s (t + 2) := by
  rw [r_lt_iff _ _ _ _ (qq_pos2 s t) (qq_pos2' s t)]
  have hd := det2_sign s t
  have hf : (0 : ℤ) < ((s.factorial * t.factorial : ℕ) : ℤ) := by positivity
  nlinarith

lemma two_gt (s t : ℕ) (h : 0 < (-1) ^ t * ((t : ℤ) + 1 - s)) : r s (t + 2) < r (s + 2) t := by
  rw [r_lt_iff _ _ _ _ (qq_pos2' s t) (qq_pos2 s t)]
  have hd := det2_sign s t
  have hf : (0 : ℤ) < ((s.factorial * t.factorial : ℕ) : ℤ) := by positivity
  nlinarith

lemma two_eq (s t : ℕ) (h : s = t + 1) : r (s + 2) t = r s (t + 2) := by
  rw [r_eq_iff _ _ _ _ (qq_pos2 s t) (qq_pos2' s t)]
  have hd := det2_sign s t
  subst h
  push_cast at hd
  linear_combination hd

lemma horiz (s t : ℕ) (h : s ≠ 0 ∨ t ≠ 1) :
    0 < (-1) ^ t * ((pp (s + 1) t : ℚ) / qq (s + 1) t - (pp s t : ℚ) / qq s t) := by
  have h1 : (0 : ℚ) < qq (s + 1) t := by exact_mod_cast qq_pos _ _ (Or.inl (by omega))
  have h2 : (0 : ℚ) < qq s t := by exact_mod_cast qq_pos _ _ h
  have hd := detH s t
  have hd' : (pp (s + 1) t : ℚ) * qq s t - pp s t * qq (s + 1) t =
      (-1) ^ t * (s.factorial : ℚ) * (t.factorial : ℚ) := by exact_mod_cast hd
  rw [div_sub_div _ _ h1.ne' h2.ne', ← mul_div_assoc,
    show (pp (s + 1) t : ℚ) * qq s t - qq (s + 1) t * pp s t =
      (-1) ^ t * (s.factorial : ℚ) * (t.factorial : ℚ) by linear_combination hd']
  have : ((-1 : ℚ) ^ t) * ((-1) ^ t * (s.factorial : ℚ) * (t.factorial : ℚ)) =
      (s.factorial : ℚ) * (t.factorial : ℚ) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  rw [this]
  positivity

lemma horiz_even (s t : ℕ) (ht : Even t) : r s t < r (s + 1) t := by
  have h := horiz s t (Or.inr (by rintro rfl; exact absurd ht (by decide)))
  rw [ht.neg_one_pow, one_mul] at h
  rw [r_eq, r_eq]
  linarith

lemma horiz_odd (s t : ℕ) (ht : Odd t) (h0 : s ≠ 0 ∨ t ≠ 1) : r (s + 1) t < r s t := by
  have h := horiz s t h0
  rw [ht.neg_one_pow] at h
  rw [r_eq, r_eq]
  linarith

/-! Steps of the chains, in terms of `L` and `U`. -/

lemma L_lt (n i : ℕ) (h : 4 * i + 3 < n) : L n i < L n (i + 1) := by
  unfold L
  have e : n - 2 * i = (n - 2 * i - 2) + 2 := by omega
  rw [e, show n - 2 * (i + 1) = n - 2 * i - 2 by omega, show 2 * (i + 1) = 2 * i + 2 by ring]
  apply two_lt
  rw [(even_two_mul i).neg_one_pow, one_mul]
  have : (((n - 2 * i - 2 : ℕ)) : ℤ) = (n : ℤ) - 2 * i - 2 := by omega
  push_cast [this]
  omega

lemma L_gt (n i : ℕ) (h1 : 2 * i + 2 ≤ n) (h2 : n < 4 * i + 3) : L n (i + 1) < L n i := by
  unfold L
  have e : n - 2 * i = (n - 2 * i - 2) + 2 := by omega
  rw [e, show n - 2 * (i + 1) = n - 2 * i - 2 by omega, show 2 * (i + 1) = 2 * i + 2 by ring]
  apply two_gt
  rw [(even_two_mul i).neg_one_pow, one_mul]
  have : (((n - 2 * i - 2 : ℕ)) : ℤ) = (n : ℤ) - 2 * i - 2 := by omega
  push_cast [this]
  omega

lemma L_eq (n i : ℕ) (h : n = 4 * i + 3) : L n i = L n (i + 1) := by
  unfold L
  have e : n - 2 * i = (n - 2 * i - 2) + 2 := by omega
  rw [e, show n - 2 * (i + 1) = n - 2 * i - 2 by omega, show 2 * (i + 1) = 2 * i + 2 by ring]
  exact two_eq _ _ (by omega)

lemma U_lt (n i : ℕ) (h1 : 2 * i + 3 ≤ n) (h2 : n < 4 * i + 5) : U n i < U n (i + 1) := by
  unfold U
  have e : n - 2 * i - 1 = (n - 2 * i - 3) + 2 := by omega
  rw [e, show n - 2 * (i + 1) - 1 = n - 2 * i - 3 by omega,
    show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring]
  apply two_lt
  rw [(odd_two_mul_add_one i).neg_one_pow]
  have : (((n - 2 * i - 3 : ℕ)) : ℤ) = (n : ℤ) - 2 * i - 3 := by omega
  push_cast [this]
  omega

lemma U_gt (n i : ℕ) (h : 4 * i + 5 < n) : U n (i + 1) < U n i := by
  unfold U
  have e : n - 2 * i - 1 = (n - 2 * i - 3) + 2 := by omega
  rw [e, show n - 2 * (i + 1) - 1 = n - 2 * i - 3 by omega,
    show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring]
  apply two_gt
  rw [(odd_two_mul_add_one i).neg_one_pow]
  have : (((n - 2 * i - 3 : ℕ)) : ℤ) = (n : ℤ) - 2 * i - 3 := by omega
  push_cast [this]
  omega

lemma U_eq (n i : ℕ) (h : n = 4 * i + 5) : U n i = U n (i + 1) := by
  unfold U
  have e : n - 2 * i - 1 = (n - 2 * i - 3) + 2 := by omega
  rw [e, show n - 2 * (i + 1) - 1 = n - 2 * i - 3 by omega,
    show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring]
  exact two_eq _ _ (by omega)

lemma L_next (n i : ℕ) (h : 2 * i ≤ n) : L n i < L (n + 1) i := by
  unfold L
  rw [show n + 1 - 2 * i = (n - 2 * i) + 1 by omega]
  exact horiz_even _ _ (even_two_mul i)

lemma U_next (n i : ℕ) (h : 2 * i + 1 ≤ n) (h2 : 2 ≤ n) : U (n + 1) i < U n i := by
  unfold U
  rw [show n + 1 - 2 * i - 1 = (n - 2 * i - 1) + 1 by omega]
  exact horiz_odd _ _ (odd_two_mul_add_one i) (by omega)

end OMA.P_mo_88260

open OMA.P_mo_88260 OMA.S_mo_88260 in
theorem OMA.solution : type_of% @OMA.S_mo_88260.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact L_lt n i (by omega)
  · rcases (show n % 4 = 3 ∨ n % 4 ≠ 3 by omega) with h | h
    · exact (L_eq n (n / 4) (by omega)).ge
    · exact (L_gt n (n / 4) (by omega) (by omega)).le
  · constructor
    · intro he
      by_contra h
      exact (L_gt n (n / 4) (by omega) (by omega)).ne' he
    · intro h
      exact L_eq n (n / 4) (by omega)
  · intro i hi h2
    exact L_gt n i (by omega) (by omega)
  · intro i hi
    exact U_gt n i (by omega)
  · intro h3
    refine ⟨?_, ?_⟩
    · rcases (show n % 4 = 1 ∨ n % 4 ≠ 1 by omega) with h | h
      · exact (U_eq n ((n - 2) / 4) (by omega)).le
      · exact (U_lt n ((n - 2) / 4) (by omega) (by omega)).le
    · constructor
      · intro he
        by_contra h
        exact (U_lt n ((n - 2) / 4) (by omega) (by omega)).ne he
      · intro h
        exact U_eq n ((n - 2) / 4) (by omega)
  · intro i hi h2
    exact U_lt n i (by omega) (by omega)
  · rcases (show n % 4 = 3 ∨ n % 4 ≠ 3 by omega) with h | h
    · rw [L_eq n (n / 4) (by omega), show (n + 1) / 4 = n / 4 + 1 by omega]
      exact (L_next n (n / 4 + 1) (by omega)).le
    · rw [show (n + 1) / 4 = n / 4 by omega]
      exact (L_next n (n / 4) (by omega)).le
  · rcases (show n % 4 = 1 ∨ n % 4 ≠ 1 by omega) with h | h
    · rw [U_eq n ((n - 2) / 4) (by omega), show (n + 1 - 2) / 4 = (n - 2) / 4 + 1 by omega]
      exact (U_next n ((n - 2) / 4 + 1) (by omega) hn).le
    · rw [show (n + 1 - 2) / 4 = (n - 2) / 4 by omega]
      exact (U_next n ((n - 2) / 4) (by omega) hn).le
