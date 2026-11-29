import OMAStatements.S_oeis_a073165
import Mathlib

/-! Proof by induction on `k`. Going from `k` to `k + 1`, `rowT` gains the factor
`P n k = ∏_{i=1}^{k+1} (n+i+k)/(i+k)` (the new column `j = k + 1`), and `hyperCoeff` gains
`R n k = (∏_{i ≤ n/2} (a_i + k)) / (∏_{j < n/2} (n - j + k)) * 2^n / (k + 1)`
(`ascPochhammer_succ_eval`). Both `P` and `R` satisfy `X (n+1) (n+k+1) = X n (n+2k+2)` with
`X 0 = 1`: for `P` the product telescopes, for `R` split on the parity of `n`. -/

namespace OMA.P_a073165
open OMA.S_oeis_a073165 Finset

def f (n i j : ℕ) : ℚ := ((n : ℚ) + i + j - 1) / ((i : ℚ) + j - 1)

lemma rowT_eq (n k : ℕ) : rowT n k = ∏ i ∈ Icc 1 k, ∏ j ∈ Icc i k, f n i j := rfl

lemma rowT_zero (n : ℕ) : rowT n 0 = 1 := by simp [rowT]

lemma rowT_succ (n k : ℕ) : rowT n (k + 1) = rowT n k * ∏ i ∈ Icc 1 (k + 1), f n i (k + 1) := by
  rw [rowT_eq, rowT_eq]
  have inner : ∀ i ∈ Icc 1 (k + 1), ∏ j ∈ Icc i (k + 1), f n i j =
      (∏ j ∈ Icc i k, f n i j) * f n i (k + 1) :=
    fun i hi => Finset.prod_Icc_succ_top (by simp at hi; omega) _
  rw [Finset.prod_congr rfl inner, Finset.prod_mul_distrib,
    Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1) (fun i => ∏ j ∈ Icc i k, f n i j),
    Finset.Icc_eq_empty (by omega : ¬ (k + 1 ≤ k)), Finset.prod_empty, mul_one]

/-! ### The factor `P` -/

def N (x : ℚ) (k : ℕ) : ℚ := ∏ i ∈ range (k + 1), (x + ((i + 1 : ℕ) : ℚ) + k)

lemma Icc_range (g : ℕ → ℚ) (k : ℕ) : ∏ i ∈ Icc 1 (k + 1), g i = ∏ i ∈ range (k + 1), g (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ _ (k + 1)]

lemma P_eq (n k : ℕ) : ∏ i ∈ Icc 1 (k + 1), f n i (k + 1) = N n k / N 0 k := by
  rw [Icc_range, N, N, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [f]
  push_cast
  ring_nf

lemma N_pos (k : ℕ) : 0 < N 0 k := by
  unfold N
  exact Finset.prod_pos fun i _ => by positivity

lemma N_succ (x : ℚ) (k : ℕ) : N (x + 1) k * (x + k + 1) = N x k * (x + 2 * k + 2) := by
  unfold N
  conv_lhs => rw [Finset.prod_range_succ]
  conv_rhs => rw [Finset.prod_range_succ']
  have e : ∏ i ∈ range k, (x + 1 + ((i + 1 : ℕ) : ℚ) + k) = ∏ i ∈ range k, (x + ((i + 1 + 1 : ℕ) : ℚ) + k) :=
    Finset.prod_congr rfl fun i _ => by push_cast; ring
  rw [e]
  push_cast
  ring

def Pq (n k : ℕ) : ℚ := N n k / N 0 k

lemma Pq_zero (k : ℕ) : Pq 0 k = 1 := by
  unfold Pq; rw [Nat.cast_zero]; exact div_self (N_pos k).ne'

lemma Pq_succ (n k : ℕ) : Pq (n + 1) k * ((n : ℚ) + k + 1) = Pq n k * ((n : ℚ) + 2 * k + 2) := by
  unfold Pq
  have := N_succ (n : ℚ) k
  push_cast
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, this]

/-! ### The factor `R` -/

def U (m k : ℕ) : ℚ := ∏ i ∈ range (m + 1), (upper i + k)

def D (n m k : ℕ) : ℚ := ∏ j ∈ range m, ((n : ℚ) - j + k)

def R (n k : ℕ) : ℚ := U (n / 2) k / D n (n / 2) k * 2 ^ n / (k + 1)

lemma D_pos (n m k : ℕ) (hm : m ≤ n) : 0 < D n m k := by
  unfold D
  refine Finset.prod_pos fun j hj => ?_
  have : (j : ℚ) < n := by exact_mod_cast (Finset.mem_range.mp hj).trans_le hm
  have : (0 : ℚ) ≤ k := by positivity
  linarith

lemma U_pos (m k : ℕ) : 0 < U m k := by
  unfold U
  refine Finset.prod_pos fun i _ => ?_
  unfold upper
  split_ifs <;> positivity

lemma R_zero (k : ℕ) : R 0 k = 1 := by
  simp [R, U, D, upper]
  field_simp
  ring

lemma R_even (m k : ℕ) : R (2 * m + 1) k * ((2 * m : ℕ) + k + 1 : ℚ) = R (2 * m) k * ((2 * m : ℕ) + 2 * k + 2 : ℚ) := by
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : (2 * m) / 2 = m := by omega
  unfold R
  rw [h1, h2]
  have hU := U_pos m k
  have hk : (0 : ℚ) < k + 1 := by positivity
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp [D]
    field_simp
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    set C := ∏ j ∈ range m', (((2 * (m' + 1) : ℕ) : ℚ) - j + k)
    have hC : 0 < C := D_pos (2 * (m' + 1)) m' k (by omega)
    have e0 : D (2 * (m' + 1)) (m' + 1) k = C * (((2 * (m' + 1) : ℕ) : ℚ) - m' + k) := by
      unfold D; rw [Finset.prod_range_succ]
    have e1 : D (2 * (m' + 1) + 1) (m' + 1) k = C * (((2 * (m' + 1) + 1 : ℕ) : ℚ) + k) := by
      unfold D
      rw [Finset.prod_range_succ']
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        push_cast; ring
      · push_cast; ring
    rw [e0, e1]
    have ha : (0 : ℚ) < ((2 * (m' + 1) : ℕ) : ℚ) - m' + k := by
      push_cast
      have : (0 : ℚ) ≤ m' := by positivity
      have : (0 : ℚ) ≤ k := by positivity
      linarith
    have hb : (0 : ℚ) < ((2 * (m' + 1) + 1 : ℕ) : ℚ) + k := by positivity
    field_simp
    push_cast
    ring

lemma R_odd (m k : ℕ) : R (2 * m + 1 + 1) k * ((2 * m + 1 : ℕ) + k + 1 : ℚ) =
    R (2 * m + 1) k * ((2 * m + 1 : ℕ) + 2 * k + 2 : ℚ) := by
  have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  unfold R
  rw [h1, h2]
  have eU : U (m + 1) k = U m k * ((2 * ((m + 1 : ℕ) : ℚ) + 1) / 2 + k) := by
    unfold U; rw [Finset.prod_range_succ _ (m + 1)]; simp [upper]
  have eD : D (2 * m + 1 + 1) (m + 1) k = D (2 * m + 1) m k * (((2 * m + 1 + 1 : ℕ) : ℚ) + k) := by
    unfold D
    rw [Finset.prod_range_succ']
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      push_cast; ring
    · push_cast; ring
  rw [eU, eD]
  have hU := U_pos m k
  have hD := D_pos (2 * m + 1) m k (by omega)
  have hk : (0 : ℚ) < k + 1 := by positivity
  have hb : (0 : ℚ) < ((2 * m + 1 + 1 : ℕ) : ℚ) + k := by positivity
  field_simp
  push_cast
  ring

lemma R_succ (n k : ℕ) : R (n + 1) k * ((n : ℚ) + k + 1) = R n k * ((n : ℚ) + 2 * k + 2) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact R_even m k
  · exact R_odd m k

lemma P_eq_R : ∀ n k : ℕ, Pq n k = R n k := by
  intro n k
  induction n with
  | zero => rw [Pq_zero, R_zero]
  | succ n ih =>
    have hP := Pq_succ n k
    have hR := R_succ n k
    have hne : ((n : ℚ) + k + 1) ≠ 0 := by positivity
    rw [ih, ← hR] at hP
    exact mul_right_cancel₀ hne hP

/-! ### The hypergeometric side -/

lemma hyper_succ (n k : ℕ) : hyperCoeff n (k + 1) = hyperCoeff n k * R n k := by
  unfold hyperCoeff R U D
  simp only [ascPochhammer_succ_eval, Finset.prod_mul_distrib, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hA : ∀ j ∈ range (n / 2), (0 : ℚ) < (n : ℚ) - j := fun j hj => by
    have : (j : ℚ) < n := by
      exact_mod_cast (Finset.mem_range.mp hj).trans_le (Nat.div_le_self n 2)
    linarith
  have h1 : (0 : ℚ) < ∏ j ∈ range (n / 2), (ascPochhammer ℚ k).eval ((n : ℚ) - j) :=
    Finset.prod_pos fun j hj => ascPochhammer_pos _ _ (hA j hj)
  have h2 : (0 : ℚ) < ∏ j ∈ range (n / 2), ((n : ℚ) - j + k) :=
    Finset.prod_pos fun j hj => by have := hA j hj; have : (0 : ℚ) ≤ k := by positivity
                                   linarith
  have h3 : (0 : ℚ) < (k.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos k
  have h4 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  field_simp
  push_cast
  ring

lemma hyper_zero (n : ℕ) : hyperCoeff n 0 = 1 := by simp [hyperCoeff]

theorem result : type_of% @OMA.S_oeis_a073165.main := by
  intro n k
  induction k with
  | zero => rw [rowT_zero, hyper_zero]
  | succ k ih =>
    rw [rowT_succ, hyper_succ, ih, P_eq, ← P_eq_R]
    rfl

end OMA.P_a073165

theorem OMA.solution : type_of% @OMA.S_oeis_a073165.main := OMA.P_a073165.result
