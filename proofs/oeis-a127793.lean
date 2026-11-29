import OMAStatements.S_oeis_a127793
import Mathlib

namespace A9P127793

open OMA.S_oeis_a127793

/-- Indicator that `k` lies on the chain `n, (n-1)/2, ...` of positive integers. -/
def A (n k : ℕ) : ℤ :=
  if h : n = 0 then 0 else (if n = k then 1 else 0) + A ((n - 1) / 2) k
termination_by n
decreasing_by omega

theorem A_zero (k : ℕ) : A 0 k = 0 := by
  rw [A, dif_pos rfl]

theorem A_pos (n k : ℕ) (h : n ≠ 0) :
    A n k = (if n = k then 1 else 0) + A ((n - 1) / 2) k := by
  rw [A, dif_neg h]

theorem A_lt (k : ℕ) : ∀ n : ℕ, n < k → A n k = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    by_cases h0 : n = 0
    · rw [h0]
      exact A_zero k
    · have h1 : A ((n - 1) / 2) k = 0 := ih ((n - 1) / 2) (by omega) (by omega)
      have h2 : (if n = k then (1 : ℤ) else 0) = 0 := if_neg (by omega)
      have h3 := A_pos n k h0
      linarith

theorem A_sum (c : ℕ → ℤ) (n N : ℕ) (h0 : n ≠ 0) (hN : n ≤ N) :
    ∑ j ∈ Finset.Icc 1 N, A n j * c j
      = c n + ∑ j ∈ Finset.Icc 1 N, A ((n - 1) / 2) j * c j := by
  have e : ∀ j ∈ Finset.Icc 1 N,
      A n j * c j = (if n = j then c j else 0) + A ((n - 1) / 2) j * c j := by
    intro j _
    rw [A_pos n j h0]
    split_ifs <;> ring
  have hm : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hN⟩
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hm]

theorem A_row : ∀ n N : ℕ, n ≤ N →
    ∑ k ∈ Finset.Icc 1 N, A n k * (((k + 2) / 2 : ℕ) : ℤ) = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hN
    by_cases h0 : n = 0
    · have z : ∑ k ∈ Finset.Icc 1 N, A n k * (((k + 2) / 2 : ℕ) : ℤ) = 0 :=
        Finset.sum_eq_zero (fun j _ => by rw [h0, A_zero, zero_mul])
      exact z.trans (by simp [h0])
    · have e : ∑ k ∈ Finset.Icc 1 N, A n k * (((k + 2) / 2 : ℕ) : ℤ)
          = (((n + 2) / 2 : ℕ) : ℤ)
            + ∑ k ∈ Finset.Icc 1 N, A ((n - 1) / 2) k * (((k + 2) / 2 : ℕ) : ℤ) :=
        A_sum (fun k => (((k + 2) / 2 : ℕ) : ℤ)) n N h0 hN
      have e2 : ∑ k ∈ Finset.Icc 1 N, A ((n - 1) / 2) k * (((k + 2) / 2 : ℕ) : ℤ)
          = (((n - 1) / 2 : ℕ) : ℤ) := ih ((n - 1) / 2) (by omega) N (by omega)
      have e3 : (n + 2) / 2 + (n - 1) / 2 = n := by omega
      have e4 : (((n + 2) / 2 : ℕ) : ℤ) + (((n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast e3
      linarith

theorem A_ind (k : ℕ) (hk : 1 ≤ k) : ∀ n N : ℕ, n ≤ N →
    ∑ j ∈ Finset.Icc 1 N, A n j * (if k ≤ j ∧ j ≤ 2 * k then (1 : ℤ) else 0)
      = if k ≤ n then 1 else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hN
    by_cases h0 : n = 0
    · have z : ∑ j ∈ Finset.Icc 1 N,
          A n j * (if k ≤ j ∧ j ≤ 2 * k then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero (fun j _ => by rw [h0, A_zero, zero_mul])
      have z2 : (if k ≤ n then (1 : ℤ) else 0) = 0 := if_neg (by omega)
      rw [z, z2]
    · have e : ∑ j ∈ Finset.Icc 1 N,
          A n j * (if k ≤ j ∧ j ≤ 2 * k then (1 : ℤ) else 0)
          = (if k ≤ n ∧ n ≤ 2 * k then (1 : ℤ) else 0)
            + ∑ j ∈ Finset.Icc 1 N,
                A ((n - 1) / 2) j * (if k ≤ j ∧ j ≤ 2 * k then (1 : ℤ) else 0) :=
        A_sum (fun j => if k ≤ j ∧ j ≤ 2 * k then (1 : ℤ) else 0) n N h0 hN
      have e2 : ∑ j ∈ Finset.Icc 1 N,
          A ((n - 1) / 2) j * (if k ≤ j ∧ j ≤ 2 * k then (1 : ℤ) else 0)
          = if k ≤ (n - 1) / 2 then 1 else 0 := ih ((n - 1) / 2) (by omega) N (by omega)
      rw [e, e2]
      split_ifs <;> omega

theorem tele {R : Type*} [CommRing R] (F : ℕ → R) (n : ℕ) (hn : 1 ≤ n) : ∀ m : ℕ,
    ∑ j ∈ Finset.Icc 1 m, (if n ≤ 2 * j then F j - F (j - 1) else 0)
      = if n ≤ 2 * m then F m - F ((n - 1) / 2) else 0 := by
  intro m
  induction m with
  | zero =>
    have h1 : Finset.Icc 1 0 = (∅ : Finset ℕ) :=
      Finset.Icc_eq_empty_of_lt (show (0 : ℕ) < 1 by omega)
    have h2 : ¬ n ≤ 2 * 0 := by omega
    rw [h1, Finset.sum_empty, if_neg h2]
  | succ m ih =>
    have h1 : 1 ≤ m + 1 := by omega
    rw [Finset.sum_Icc_succ_top h1, ih]
    have hs : m + 1 - 1 = m := by omega
    rw [hs]
    by_cases h1 : n ≤ 2 * m
    · have h2 : n ≤ 2 * (m + 1) := by omega
      simp only [if_pos h1, if_pos h2] <;> ring
    · by_cases h2 : n ≤ 2 * (m + 1)
      · have hf : (n - 1) / 2 = m := by omega
        simp only [if_neg h1, if_pos h2, hf, zero_add]
      · simp only [if_neg h1, if_neg h2, add_zero]

theorem tMat_pos (n k : ℕ) (h : 1 ≤ k ∧ k ≤ n ∧ n ≤ 2 * k) :
    tMat n k = 1 / (((n + 2) / 2 : ℕ) : ℚ) := by
  unfold tMat
  exact if_pos h

theorem tMat_neg (n k : ℕ) (h : ¬ (1 ≤ k ∧ k ≤ n ∧ n ≤ 2 * k)) : tMat n k = 0 := by
  unfold tMat
  exact if_neg h

theorem d_ne (n : ℕ) : (((n + 2) / 2 : ℕ) : ℚ) ≠ 0 := by
  have h : (n + 2) / 2 ≠ 0 := by omega
  exact_mod_cast h

theorem rowsum_t (n : ℕ) (hn : 1 ≤ n) : ∑ k ∈ Finset.Icc 1 n, tMat n k = 1 := by
  have hD := d_ne n
  have e : ∀ k ∈ Finset.Icc 1 n, tMat n k
      = (1 / (((n + 2) / 2 : ℕ) : ℚ))
        * (if n ≤ 2 * k then (k : ℚ) - ((k - 1 : ℕ) : ℚ) else 0) := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    by_cases h : n ≤ 2 * k
    · have c : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
        rw [Nat.cast_sub h1, Nat.cast_one]
      rw [tMat_pos n k ⟨h1, h2, h⟩, if_pos h, c]
      ring
    · rw [tMat_neg n k (fun hh => h hh.2.2), if_neg h, mul_zero]
  have s1 : ∑ k ∈ Finset.Icc 1 n, tMat n k
      = ∑ k ∈ Finset.Icc 1 n, (1 / (((n + 2) / 2 : ℕ) : ℚ))
        * (if n ≤ 2 * k then (k : ℚ) - ((k - 1 : ℕ) : ℚ) else 0) :=
    Finset.sum_congr rfl e
  have s2 : ∑ k ∈ Finset.Icc 1 n, (1 / (((n + 2) / 2 : ℕ) : ℚ))
        * (if n ≤ 2 * k then (k : ℚ) - ((k - 1 : ℕ) : ℚ) else 0)
      = (1 / (((n + 2) / 2 : ℕ) : ℚ))
        * ∑ k ∈ Finset.Icc 1 n, (if n ≤ 2 * k then (k : ℚ) - ((k - 1 : ℕ) : ℚ) else 0) :=
    (Finset.mul_sum _ _ _).symm
  have t : ∑ k ∈ Finset.Icc 1 n, (if n ≤ 2 * k then (k : ℚ) - ((k - 1 : ℕ) : ℚ) else 0)
      = if n ≤ 2 * n then (n : ℚ) - (((n - 1) / 2 : ℕ) : ℚ) else 0 :=
    tele (fun j : ℕ => (j : ℚ)) n hn n
  have h3 : n ≤ 2 * n := by omega
  have e3 : (n + 2) / 2 + (n - 1) / 2 = n := by omega
  have e4 : (((n + 2) / 2 : ℕ) : ℚ) + (((n - 1) / 2 : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast e3
  have e5 : (n : ℚ) - (((n - 1) / 2 : ℕ) : ℚ) = (((n + 2) / 2 : ℕ) : ℚ) := by linarith
  rw [s1, s2, t, if_pos h3, e5, mul_comm]
  exact mul_one_div_cancel hD

/-- The integer inverse triangle. -/
def T (n k : ℕ) : ℤ := (A n k - A (n - 1) k) * (((k + 2) / 2 : ℕ) : ℤ)

theorem T_cast (n k : ℕ) :
    ((T n k : ℤ) : ℚ)
      = (((A n k : ℤ) : ℚ) - ((A (n - 1) k : ℤ) : ℚ)) * (((k + 2) / 2 : ℕ) : ℚ) := by
  unfold T
  rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast]

theorem T_zero (n k : ℕ) (h : n < k) : T n k = 0 := by
  unfold T
  rw [A_lt k n h, A_lt k (n - 1) (by omega), sub_zero, zero_mul]

theorem left_inv (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 n, tMat n j * ((T j k : ℤ) : ℚ) = if n = k then 1 else 0 := by
  have hD := d_ne n
  have e : ∀ j ∈ Finset.Icc 1 n, tMat n j * ((T j k : ℤ) : ℚ)
      = ((((k + 2) / 2 : ℕ) : ℚ) / (((n + 2) / 2 : ℕ) : ℚ))
        * (if n ≤ 2 * j then ((A j k : ℤ) : ℚ) - ((A (j - 1) k : ℤ) : ℚ) else 0) := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    rw [T_cast]
    by_cases h : n ≤ 2 * j
    · rw [tMat_pos n j ⟨h1, h2, h⟩, if_pos h]
      ring
    · rw [tMat_neg n j (fun hh => h hh.2.2), if_neg h, zero_mul, mul_zero]
  have s1 : ∑ j ∈ Finset.Icc 1 n, tMat n j * ((T j k : ℤ) : ℚ)
      = ∑ j ∈ Finset.Icc 1 n, ((((k + 2) / 2 : ℕ) : ℚ) / (((n + 2) / 2 : ℕ) : ℚ))
        * (if n ≤ 2 * j then ((A j k : ℤ) : ℚ) - ((A (j - 1) k : ℤ) : ℚ) else 0) :=
    Finset.sum_congr rfl e
  have s2 : ∑ j ∈ Finset.Icc 1 n, ((((k + 2) / 2 : ℕ) : ℚ) / (((n + 2) / 2 : ℕ) : ℚ))
        * (if n ≤ 2 * j then ((A j k : ℤ) : ℚ) - ((A (j - 1) k : ℤ) : ℚ) else 0)
      = ((((k + 2) / 2 : ℕ) : ℚ) / (((n + 2) / 2 : ℕ) : ℚ))
        * ∑ j ∈ Finset.Icc 1 n,
          (if n ≤ 2 * j then ((A j k : ℤ) : ℚ) - ((A (j - 1) k : ℤ) : ℚ) else 0) :=
    (Finset.mul_sum _ _ _).symm
  have t : ∑ j ∈ Finset.Icc 1 n,
        (if n ≤ 2 * j then ((A j k : ℤ) : ℚ) - ((A (j - 1) k : ℤ) : ℚ) else 0)
      = if n ≤ 2 * n then ((A n k : ℤ) : ℚ) - ((A ((n - 1) / 2) k : ℤ) : ℚ) else 0 :=
    tele (fun j : ℕ => ((A j k : ℤ) : ℚ)) n hn n
  have h3 : n ≤ 2 * n := by omega
  have ap : A n k = (if n = k then 1 else 0) + A ((n - 1) / 2) k := A_pos n k (by omega)
  have q : ((A n k : ℤ) : ℚ) - ((A ((n - 1) / 2) k : ℤ) : ℚ) = if n = k then 1 else 0 := by
    rw [ap, Int.cast_add]
    by_cases hnk : n = k
    · rw [if_pos hnk, if_pos hnk, Int.cast_one]
      ring
    · rw [if_neg hnk, if_neg hnk, Int.cast_zero]
      ring
  rw [s1, s2, t, if_pos h3, q]
  by_cases hnk : n = k
  · rw [if_pos hnk, mul_one, hnk]
    exact div_self (d_ne k)
  · rw [if_neg hnk, mul_zero]

theorem right_term (x y D : ℚ) (hD : D ≠ 0) : (x - y) * D * (1 / D) = x - y := by
  rw [mul_assoc, mul_one_div_cancel hD, mul_one]

theorem right_inv (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 n, ((T n j : ℤ) : ℚ) * tMat j k = if n = k then 1 else 0 := by
  have e : ∀ j ∈ Finset.Icc 1 n, ((T n j : ℤ) : ℚ) * tMat j k
      = (((A n j * (if k ≤ j ∧ j ≤ 2 * k then (1 : ℤ) else 0)
          - A (n - 1) j * (if k ≤ j ∧ j ≤ 2 * k then (1 : ℤ) else 0) : ℤ)) : ℚ) := by
    intro j _
    rw [T_cast]
    by_cases h : k ≤ j ∧ j ≤ 2 * k
    · have r : (((A n j * (if k ≤ j ∧ j ≤ 2 * k then (1 : ℤ) else 0)
          - A (n - 1) j * (if k ≤ j ∧ j ≤ 2 * k then (1 : ℤ) else 0) : ℤ)) : ℚ)
          = ((A n j : ℤ) : ℚ) - ((A (n - 1) j : ℤ) : ℚ) := by
        simp only [if_pos h, mul_one, Int.cast_sub]
      rw [r, tMat_pos j k ⟨hk, h.1, h.2⟩]
      exact right_term _ _ _ (d_ne j)
    · rw [tMat_neg j k (fun hh => h ⟨hh.2.1, hh.2.2⟩)]
      simp only [if_neg h, mul_zero, sub_zero, Int.cast_zero]
  have s1 : ∑ j ∈ Finset.Icc 1 n, ((T n j : ℤ) : ℚ) * tMat j k
      = ∑ j ∈ Finset.Icc 1 n,
        (((A n j * (if k ≤ j ∧ j ≤ 2 * k then (1 : ℤ) else 0)
          - A (n - 1) j * (if k ≤ j ∧ j ≤ 2 * k then (1 : ℤ) else 0) : ℤ)) : ℚ) :=
    Finset.sum_congr rfl e
  have g1 := A_ind k hk n n le_rfl
  have g2 := A_ind k hk (n - 1) n (by omega)
  have z : (if k ≤ n then (1 : ℤ) else 0) - (if k ≤ n - 1 then (1 : ℤ) else 0)
      = if n = k then 1 else 0 := by
    split_ifs <;> omega
  rw [s1, ← Int.cast_sum, Finset.sum_sub_distrib, g1, g2, z]
  split_ifs <;> simp

theorem rowsum_T (n : ℕ) (hn : 1 ≤ n) : ∑ k ∈ Finset.Icc 1 n, T n k = 1 := by
  have e : ∀ k ∈ Finset.Icc 1 n, T n k
      = A n k * (((k + 2) / 2 : ℕ) : ℤ) - A (n - 1) k * (((k + 2) / 2 : ℕ) : ℤ) := by
    intro k _
    unfold T
    ring
  have g1 := A_row n n le_rfl
  have g2 := A_row (n - 1) n (by omega)
  have c : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, g1, g2, c]
  ring

end A9P127793

theorem OMA.solution : type_of% @OMA.S_oeis_a127793.main := by
  exact ⟨A9P127793.rowsum_t, A9P127793.T, A9P127793.T_zero, A9P127793.left_inv,
    A9P127793.right_inv, A9P127793.rowsum_T⟩
