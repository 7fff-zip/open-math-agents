import OMAStatements.S_oeis_a229795
import Mathlib

open OMA.S_oeis_a229795 Finset

private def oneIf (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

private def good {n : ℕ} (a b c d : Fin (n+1)) : Prop :=
  (a<c ∨ (a=c ∧ b≤d)) ∧ (a<b ∨ (a=b ∧ c≤d))

private instance {n : ℕ} (a b c d : Fin (n+1)) : Decidable (good a b c d) := by
  unfold good
  infer_instance

private theorem split_count {n : ℕ} (a b c d : Fin (n+1)) :
    oneIf (good a b c d) =
      oneIf (a<b)*oneIf (a<c) +
      (if b=a then oneIf (a<c)*oneIf (c≤d) else 0) +
      (if c=a then oneIf (a<b)*oneIf (b≤d) else 0) +
      (if b=a then if c=a then oneIf (a≤d) else 0 else 0) := by
  by_cases hb : a=b
  · subst b
    by_cases hc : a=c
    · subst c
      simp [good, oneIf]
    · by_cases h : a<c <;> simp [good, oneIf, hc, Ne.symm hc, h]
  · by_cases hc : a=c
    · subst c
      by_cases h : a<b <;> simp [good, oneIf, hb, Ne.symm hb, h]
    · by_cases h : a<b <;> by_cases k : a<c <;>
        simp [good, oneIf, hb, Ne.symm hb, hc, Ne.symm hc, h, k]

private theorem array_sum (n : ℕ) : (a n : ℤ) =
    ∑ a : Fin (n+1), ∑ b : Fin (n+1), ∑ c : Fin (n+1), ∑ d : Fin (n+1), oneIf (good a b c d) := by
  let e := (finTwoArrowEquiv (Fin 2 → Fin (n+1))).trans
    (Equiv.prodCongr (finTwoArrowEquiv (Fin (n+1))) (finTwoArrowEquiv (Fin (n+1))))
  unfold a
  rw [Finset.card_filter]
  push_cast
  calc
    _ = ∑ x : (Fin (n+1) × Fin (n+1)) × (Fin (n+1) × Fin (n+1)),
        oneIf (good x.1.1 x.1.2 x.2.1 x.2.2) := by
      apply Fintype.sum_equiv e
      intro x
      change (if good (x 0 0) (x 0 1) (x 1 0) (x 1 1) then (1:ℤ) else 0) =
        oneIf (good (x 0 0) (x 0 1) (x 1 0) (x 1 1))
      rfl
    _ = _ := by simp only [Fintype.sum_prod_type]

private theorem upper_count {n : ℕ} (a : Fin (n+1)) :
    (∑ b : Fin (n+1), oneIf (a<b)) = (n:ℤ)-a.val := by
  unfold oneIf
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [show (univ.filter fun b : Fin (n+1) => a<b) = Ioi a by ext b; simp]
  rw [Fin.card_Ioi]
  omega

private theorem upper_eq_count {n : ℕ} (a : Fin (n+1)) :
    (∑ b : Fin (n+1), oneIf (a≤b)) = (n:ℤ)-a.val+1 := by
  unfold oneIf
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [show (univ.filter fun b : Fin (n+1) => a≤b) = Ici a by ext b; simp]
  rw [Fin.card_Ici]
  omega

private theorem count_pairs {n : ℕ} (a : Fin (n+1)) :
    2 * (∑ b : Fin (n+1), ∑ d : Fin (n+1), oneIf (a<b)*oneIf (b≤d)) =
      ((n:ℤ)-a.val)*((n:ℤ)-a.val+1) := by
  let T := ∑ b : Fin (n+1), ∑ d : Fin (n+1), oneIf (a<b)*oneIf (b≤d)
  let U := ∑ b : Fin (n+1), ∑ d : Fin (n+1),
    oneIf (a<b)*oneIf (a<d)*oneIf (b≤d)
  let V := ∑ b : Fin (n+1), ∑ d : Fin (n+1),
    oneIf (a<b)*oneIf (a<d)*oneIf (d≤b)
  have hTU : T = U := by
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro d _
    unfold oneIf
    split_ifs <;> simp_all only [Fin.lt_def,Fin.le_def] <;> omega
  have hUV : U = V := by
    unfold U V
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro d _
    ring
  have hp (b d : Fin (n+1)) : oneIf (b≤d)+oneIf (d≤b)=1+oneIf (b=d) := by
    rcases lt_trichotomy b d with h | h | h
    · simp [oneIf, h.le, not_le_of_gt h, h.ne]
    · subst d; simp [oneIf]
    · simp [oneIf, h.le, not_le_of_gt h, h.ne']
  have hu : U+V = ((n:ℤ)-a.val)^2+((n:ℤ)-a.val) := by
    unfold U V
    simp_rw [← sum_add_distrib, ← mul_add, hp, mul_add, mul_one]
    simp only [sum_add_distrib]
    congr 1
    · simp_rw [← mul_sum, upper_count, ← sum_mul, upper_count]
      ring
    · conv_lhs =>
        arg 2
        ext b
        rw [show (∑ d : Fin (n+1), oneIf (a<b)*oneIf (a<d)*oneIf (b=d)) = oneIf (a<b) by
          simp only [oneIf, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
          split_ifs <;> rfl]
      exact upper_count a
  change 2*T = _
  rw [hTU]
  rw [← hUV] at hu
  nlinarith

private theorem total (n : ℕ) :
    (a n : ℤ) = ∑ i : Fin (n+1), (((n:ℤ)+1) * ((n:ℤ)-i.val)^2 + (((n:ℤ)-i.val)+1)^2) := by
  rw [array_sum]
  apply sum_congr rfl
  intro i _
  simp_rw [split_count]
  simp only [sum_add_distrib]
  have h1 :
      (∑ b : Fin (n+1), ∑ c : Fin (n+1), ∑ _d : Fin (n+1), oneIf (i<b)*oneIf (i<c)) =
      ((n:ℤ)+1) * ((n:ℤ)-i.val)^2 := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [← mul_assoc, ← mul_sum, upper_count, ← sum_mul, ← mul_sum, upper_count]
    push_cast
    ring
  have h2 :
      (∑ b : Fin (n+1), ∑ c : Fin (n+1), ∑ d : Fin (n+1),
        if b=i then oneIf (i<c)*oneIf (c≤d) else 0) =
      ∑ c : Fin (n+1), ∑ d : Fin (n+1), oneIf (i<c)*oneIf (c≤d) := by
    simp [sum_ite_irrel]
  have h3 :
      (∑ b : Fin (n+1), ∑ c : Fin (n+1), ∑ d : Fin (n+1),
        if c=i then oneIf (i<b)*oneIf (b≤d) else 0) =
      ∑ b : Fin (n+1), ∑ d : Fin (n+1), oneIf (i<b)*oneIf (b≤d) := by
    simp [sum_ite_irrel]
  have h4 :
      (∑ b : Fin (n+1), ∑ c : Fin (n+1), ∑ d : Fin (n+1),
        if b=i then if c=i then oneIf (i≤d) else 0 else 0) =
      ((n:ℤ)-i.val)+1 := by
    simp [sum_ite_irrel, upper_eq_count]
  rw [h1,h2,h3,h4]
  have h := count_pairs i
  nlinarith

private def poly (n : ℤ) : ℤ := (n+2)*n*(n+1)*(2*n+1)+6*(n+1)^2

private theorem closed (n : ℕ) : 6*(a n : ℤ) = poly n := by
  have hlin (m : ℕ) : 2*(∑ i ∈ range (m+1), (i:ℤ)) = (m:ℤ)*(m+1) := by
    induction m with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      push_cast
      linarith only [ih]
  have hsq (m : ℕ) : 6*(∑ i ∈ range (m+1), (i:ℤ)^2) = (m:ℤ)*(m+1)*(2*m+1) := by
    induction m with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      push_cast
      linarith only [ih]
  rw [total, Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    (((n:ℤ)+1) * ((n:ℤ)-(i:ℤ))^2 + (((n:ℤ)-(i:ℤ))+1)^2))]
  have h :
      (∑ i ∈ range (n+1), (((n:ℤ)+1) * ((n:ℤ)-(i:ℤ))^2 + (((n:ℤ)-(i:ℤ))+1)^2)) =
      ∑ i ∈ range (n+1), (((n:ℤ)+2)*(i:ℤ)^2+2*(i:ℤ)+1) := by
    rw [← sum_range_reflect (fun i => (((n:ℤ)+1) * ((n:ℤ)-(i:ℤ))^2 + (((n:ℤ)-(i:ℤ))+1)^2))]
    apply sum_congr rfl
    intro i hi
    rw [show n+1-1-i = n-i by omega, Nat.cast_sub (by have := mem_range.mp hi; omega)]
    ring
  rw [h]
  simp_rw [sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  unfold poly
  linear_combination ((n:ℤ)+2)*hsq n + 6*hlin n

private theorem recurrence (n : ℕ) (h : 5 < n) :
    (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4)
        + a (n - 5) := by
  have H := closed n
  have H1 := closed (n-1)
  have H2 := closed (n-2)
  have H3 := closed (n-3)
  have H4 := closed (n-4)
  have H5 := closed (n-5)
  unfold poly at *
  simp only [Nat.cast_sub (show 1≤n by omega), Nat.cast_sub (show 2≤n by omega),
    Nat.cast_sub (show 3≤n by omega), Nat.cast_sub (show 4≤n by omega), Nat.cast_sub (show 5≤n by omega)] at *
  have hz : 6*((a n : ℤ) - (5*a (n-1) - 10*a (n-2) + 10*a (n-3) - 5*a (n-4) + a (n-5))) = 0 := by
    linear_combination H-5*H1+10*H2-10*H3+5*H4-H5
  omega

private def f (n : ℕ) : ℤ := if n=0 then 0 else a n

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a229795.main := by
  refine ⟨recurrence, ?_⟩
  change ((1-X)^5 : PowerSeries ℤ) * PowerSeries.mk f = _
  rw [show ((1-X)^5 : PowerSeries ℤ) =
      1-C (5:ℤ)*X^1+C (10:ℤ)*X^2-C (10:ℤ)*X^3+C (5:ℤ)*X^4-X^5 by
    simp only [map_ofNat]; ring]
  rw [show (X : PowerSeries ℤ)*(7-6*X+11*X^2-5*X^3+X^4) =
      C (7:ℤ)*X^1-C (6:ℤ)*X^2+C (11:ℤ)*X^3-C (5:ℤ)*X^4+X^5 by
    simp only [map_ofNat]; ring]
  simp only [add_mul, sub_mul, one_mul, mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow_mul', coeff_mk]
  by_cases h : 5<n
  · simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero, sub_zero]
    simp (disch := omega) only [f, if_neg]
    linarith [recurrence n h]
  · have h1 := closed 1
    have h2 := closed 2
    have h3 := closed 3
    have h4 := closed 4
    have h5 := closed 5
    norm_num [poly] at h1 h2 h3 h4 h5
    interval_cases n <;> norm_num [f] <;> omega