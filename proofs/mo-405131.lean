import OMAStatements.S_mo_405131
import Mathlib

namespace P405131

open Polynomial

lemma rr_deriv (p : ℝ[X]) (h : p.roots.card = p.natDegree) :
    (derivative p).roots.card = (derivative p).natDegree := by
  have h1 := card_roots_le_derivative p
  have h2 := card_roots' (derivative p)
  have h3 := natDegree_derivative_le p
  omega

lemma rr_iter (p : ℝ[X]) (h : p.roots.card = p.natDegree) :
    ∀ d : ℕ, (derivative^[d] p).roots.card = (derivative^[d] p).natDegree := by
  intro d
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact rr_deriv _ ih

lemma low_step (q : ℝ[X]) (a : ℝ) (h : 2 * q.coeff 0 * q.coeff 2 ≤ q.coeff 1 ^ 2) :
    2 * ((X - C a) * q).coeff 0 * ((X - C a) * q).coeff 2 ≤ ((X - C a) * q).coeff 1 ^ 2 := by
  have e0 : ((X - C a) * q).coeff 0 = -a * q.coeff 0 := by simp [sub_mul]
  have e1 : ((X - C a) * q).coeff 1 = q.coeff 0 - a * q.coeff 1 := by
    simp [sub_mul, coeff_C_mul]
  have e2 : ((X - C a) * q).coeff 2 = q.coeff 1 - a * q.coeff 2 := by
    simp [sub_mul, coeff_C_mul]
  rw [e0, e1, e2]
  nlinarith [sq_nonneg (q.coeff 0), mul_nonneg (sq_nonneg a) (sub_nonneg.2 h)]

lemma low_prod (c : ℝ) (s : Multiset ℝ) :
    2 * (C c * (s.map fun a => X - C a).prod).coeff 0 * (C c * (s.map fun a => X - C a).prod).coeff 2
      ≤ (C c * (s.map fun a => X - C a).prod).coeff 1 ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [coeff_C]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm]
    exact low_step _ a ih

lemma low_rr (p : ℝ[X]) (h : p.roots.card = p.natDegree) :
    2 * p.coeff 0 * p.coeff 2 ≤ p.coeff 1 ^ 2 := by
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C h]
  exact low_prod _ _

lemma esymm_cons (s : Multiset ℝ) (a : ℝ) (n : ℕ) :
    (a ::ₘ s).esymm (n + 1) = s.esymm (n + 1) + a * s.esymm n := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
  congr 1
  rw [← Multiset.sum_map_mul_left]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  simp

lemma esymm_zero' (s : Multiset ℝ) : s.esymm 0 = 1 := by
  simp [Multiset.esymm]

lemma esymm_big (s : Multiset ℝ) (n : ℕ) (h : s.card < n) : s.esymm n = 0 := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_eq_empty _ h]
  simp

lemma newton (s : Multiset ℝ) (k : ℕ) : s.esymm k * s.esymm (k + 2) ≤ s.esymm (k + 1) ^ 2 := by
  by_cases hN : s.card < k + 2
  · rw [esymm_big s (k + 2) hN, mul_zero]; exact sq_nonneg _
  push Not at hN
  set N := s.card with hNdef
  set P : ℝ[X] := (s.map fun r => X + C r).prod with hP
  have hP' : P = ((s.map Neg.neg).map fun a => X - C a).prod := by
    rw [hP, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro x _
    simp [sub_eq_add_neg]
  have hrr : P.roots.card = P.natDegree := by
    rw [hP', roots_multiset_prod_X_sub_C, natDegree_multiset_prod_X_sub_C_eq_card]
  set d := N - (k + 2) with hd
  have hq := low_rr _ (rr_iter P hrr d)
  rw [coeff_iterate_derivative, coeff_iterate_derivative, coeff_iterate_derivative] at hq
  rw [hP, Multiset.prod_X_add_C_coeff s (by omega), Multiset.prod_X_add_C_coeff s (by omega),
    Multiset.prod_X_add_C_coeff s (by omega)] at hq
  have i0 : N - (0 + d) = k + 2 := by omega
  have i1 : N - (1 + d) = k + 1 := by omega
  have i2 : N - (2 + d) = k := by omega
  rw [← hNdef, i0, i1, i2] at hq
  simp only [nsmul_eq_mul] at hq
  rw [show 0 + d = d by omega, show 1 + d = d + 1 by omega, show 2 + d = d + 2 by omega] at hq
  have fN1 : (d + 1).descFactorial d = (d + 1) * d.factorial := by
    have h := Nat.factorial_mul_descFactorial (show d ≤ d + 1 by omega)
    rw [Nat.add_sub_cancel_left, Nat.factorial_one, one_mul, Nat.factorial_succ] at h
    exact h
  have fN2 : (d + 2).descFactorial d * 2 = (d + 2) * (d + 1) * d.factorial := by
    have h := Nat.factorial_mul_descFactorial (show d ≤ d + 2 by omega)
    rw [Nat.add_sub_cancel_left] at h
    have e : (d + 2).factorial = (d + 2) * (d + 1) * d.factorial := by
      rw [show d + 2 = (d + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]; ring
    have e2 : (2 : ℕ).factorial = 2 := rfl
    rw [e, e2] at h
    linarith
  have f0 : (d.descFactorial d : ℝ) = (d.factorial : ℝ) := by
    rw [Nat.descFactorial_self]
  have f1 : ((d + 1).descFactorial d : ℝ) = (d + 1) * (d.factorial : ℝ) := by
    rw [fN1]; push_cast; ring
  have f2 : ((d + 2).descFactorial d : ℝ) * 2 = (d + 2) * (d + 1) * (d.factorial : ℝ) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) fN2
    push_cast at this
    linarith
  have hA : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  set A : ℝ := (d.factorial : ℝ) with hAdef
  set e0 := s.esymm k
  set e1 := s.esymm (k + 1)
  set e2 := s.esymm (k + 2)
  rw [f0, f1] at hq
  have hq2 : (d + 2) * (d + 1) * A ^ 2 * (e2 * e0) ≤ (d + 1) ^ 2 * A ^ 2 * e1 ^ 2 := by
    have : 2 * (A * e2) * ((d + 2).descFactorial d * e0) =
        ((d + 2).descFactorial d * 2) * A * e2 * e0 := by ring
    rw [this, f2] at hq
    nlinarith
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hq3 : (d + 2) * (e2 * e0) ≤ (d + 1) * e1 ^ 2 := by
    have hpos : (0 : ℝ) < (d + 1) * A ^ 2 := by positivity
    have : (d + 1) * A ^ 2 * ((d + 2) * (e2 * e0)) ≤ (d + 1) * A ^ 2 * ((d + 1) * e1 ^ 2) := by
      nlinarith
    exact le_of_mul_le_mul_left this hpos
  by_cases hs : 0 ≤ e2 * e0
  · nlinarith [sq_nonneg e1]
  · nlinarith [sq_nonneg e1]

end P405131

namespace P405131

lemma cone : ∀ (k : ℕ) (s : Multiset ℝ) (a : ℝ),
    (∀ j, 1 ≤ j → j ≤ k → 0 < (a ::ₘ s).esymm j) → ∀ j, j < k → 0 < s.esymm j := by
  intro k
  induction k with
  | zero => intro s a _ j hj; omega
  | succ k ih =>
    intro s a h j hj
    have ih' := ih s a (fun j h1 h2 => h j h1 (by omega))
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact ih' j hj
    · cases j with
      | zero => rw [esymm_zero']; exact one_pos
      | succ k' =>
        have hb := ih' k' (by omega)
        have h1 := h (k' + 1) (by omega) (by omega)
        have h2 := h (k' + 2) (by omega) (by omega)
        rw [esymm_cons] at h1 h2
        have hn := newton s k'
        by_contra hc
        push Not at hc
        rcases le_or_gt a 0 with ha | ha
        · nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hb.le]
        · have hab : -s.esymm (k' + 1) < a * s.esymm k' := by linarith
          have hd : -(a * s.esymm (k' + 1)) < s.esymm (k' + 2) := by linarith
          have h3 : s.esymm k' * (-(a * s.esymm (k' + 1))) < s.esymm k' * s.esymm (k' + 2) :=
            mul_lt_mul_of_pos_left hd hb
          have h4 : (-s.esymm (k' + 1)) * (-s.esymm (k' + 1)) ≤
              (a * s.esymm k') * (-s.esymm (k' + 1)) :=
            mul_le_mul_of_nonneg_right hab.le (by linarith)
          nlinarith

lemma S_eq {n : ℕ} (j : ℕ) (lam : Fin n → ℝ) :
    OMA.S_mo_405131.S j lam = (Finset.univ.val.map lam).esymm j := by
  rw [Finset.esymm_map_val]
  rfl

lemma univ_val {n : ℕ} (j : Fin n) :
    (Finset.univ : Finset (Fin n)).val = j ::ₘ (Finset.univ.erase j).val := by
  rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_univ_val j)]

end P405131

theorem OMA.solution : type_of% @OMA.S_mo_405131.main := by
  intro n k hk hkn lam hlam j
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set s : Multiset ℝ := (Finset.univ.erase j).val.map lam with hs
  have hf : (fun t : ℝ => OMA.S_mo_405131.S (k' + 1) (Function.update lam j t)) =
      fun t => s.esymm (k' + 1) + t * s.esymm k' := by
    funext t
    rw [P405131.S_eq, P405131.univ_val j, Multiset.map_cons, Function.update_self,
      P405131.esymm_cons]
    have : (Finset.univ.erase j).val.map (Function.update lam j t) = s := by
      rw [hs]
      apply Multiset.map_congr rfl
      intro i hi
      have : i ≠ j := Finset.ne_of_mem_erase (Finset.mem_val.mp hi)
      simp [Function.update_of_ne this]
    rw [this]
  have hder : HasDerivAt (fun t => s.esymm (k' + 1) + t * s.esymm k') (s.esymm k') (lam j) := by
    simpa using ((hasDerivAt_id (lam j)).mul_const (s.esymm k')).const_add (s.esymm (k' + 1))
  rw [hf, hder.deriv]
  refine P405131.cone (k' + 1) s (lam j) (fun i h1 h2 => ?_) k' (by omega)
  have := hlam i h1 h2
  rw [P405131.S_eq, P405131.univ_val j, Multiset.map_cons] at this
  exact this
