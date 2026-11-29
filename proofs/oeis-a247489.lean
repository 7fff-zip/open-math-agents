import OMAStatements.S_oeis_a247489

/-!
# OEIS A247489: proof of the hypergeometric identity

AI-assisted (Claude). Credit @timlantin.

The identity holds term by term: the m-th hypergeometric term equals
`binomial(n-(k-1)m, m)`. Writing `P N = prod_{t<N} (t - n)`, the numerator product is
`P (k m) / k^(k m)`, the denominator product is `P ((k-1) m) / (k-1)^((k-1) m)`, and
`P N * (n-N)! = (-1)^N * n!` for `N ≤ n`. The hypothesis `(k-1)^2 ≤ n` is not used.
-/

open Finset

namespace OMA.P247489

open OMA.S_oeis_a247489

/-- `P n N = prod_{t<N} (t - n)`. -/
def P (n N : ℕ) : ℚ := ∏ t ∈ range N, ((t : ℚ) - n)

theorem P_fact (n N : ℕ) (h : N ≤ n) :
    P n N * (((n - N).factorial : ℕ) : ℚ) = (-1) ^ N * ((n.factorial : ℕ) : ℚ) := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    have ih' := ih (by omega)
    have e : n - N = (n - (N + 1)) + 1 := by omega
    rw [e, Nat.factorial_succ] at ih'
    push_cast at ih'
    have hc : (((n - (N + 1) : ℕ)) : ℚ) + 1 = (n : ℚ) - N := by
      rw [Nat.cast_sub h]; push_cast; ring
    rw [hc] at ih'
    have hs : P n (N + 1) = P n N * ((N : ℚ) - n) := by
      unfold P; rw [Finset.prod_range_succ]
    rw [hs, pow_succ]
    linear_combination -ih'

theorem prod_poch (K n m : ℕ) :
    ∏ j ∈ range K, poch (((j : ℚ) - n) / (K : ℚ)) m = P n (K * m) / (K : ℚ) ^ (K * m) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [P]
  · have hK' : (K : ℚ) ≠ 0 := by positivity
    induction m with
    | zero => simp [poch, P]
    | succ m ih =>
      have h1 : ∀ j ∈ range K, poch (((j : ℚ) - n) / (K : ℚ)) (m + 1)
          = poch (((j : ℚ) - n) / (K : ℚ)) m * ((((K * m + j : ℕ) : ℚ) - n) / (K : ℚ)) := by
        intro j _
        have h0 : poch (((j : ℚ) - n) / (K : ℚ)) (m + 1)
            = poch (((j : ℚ) - n) / (K : ℚ)) m * (((j : ℚ) - n) / (K : ℚ) + m) := by
          unfold poch; rw [Finset.prod_range_succ]
        rw [h0]
        congr 1
        push_cast
        field_simp
        try ring
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ih, Finset.prod_div_distrib,
        Finset.prod_const, Finset.card_range]
      have h2 : P n (K * (m + 1))
          = P n (K * m) * ∏ j ∈ range K, ((((K * m + j : ℕ) : ℚ)) - n) := by
        unfold P; rw [Nat.mul_succ, Finset.prod_range_add]
      rw [h2, Nat.mul_succ, pow_add]
      field_simp

theorem term_eq (k n m : ℕ) (hk : 1 ≤ k) (hm : k * m ≤ n) :
    (∏ j ∈ range k, poch (((j : ℚ) - n) / k) m) /
      (∏ j ∈ range (k - 1), poch (((j : ℚ) - n) / ((k - 1 : ℕ) : ℚ)) m) *
      z k ^ m / (m.factorial : ℚ) = ((Nat.choose (n - (k - 1) * m) m : ℕ) : ℚ) := by
  rw [prod_poch k n m, prod_poch (k - 1) n m]
  have hab : k * m = (k - 1) * m + m := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [Nat.succ_mul]
  have hb : (k - 1) * m ≤ n := by omega
  have hmb : m ≤ n - (k - 1) * m := by omega
  have hsub : n - (k - 1) * m - m = n - k * m := by omega
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  have hc : (((k - 1 : ℕ)) : ℚ) ^ ((k - 1) * m) ≠ 0 := by
    rcases Nat.eq_zero_or_pos (k - 1) with h0 | h0
    · rw [h0]; simp
    · have : (((k - 1 : ℕ)) : ℚ) ≠ 0 := by positivity
      exact pow_ne_zero _ this
  have hz : z k ^ m = (-1) ^ m * (k : ℚ) ^ (k * m) / (((k - 1 : ℕ)) : ℚ) ^ ((k - 1) * m) := by
    unfold z
    rw [neg_div, neg_pow, div_pow, ← pow_mul, ← pow_mul, mul_div_assoc]
  rw [hz]
  have h1 := P_fact n (k * m) hm
  have h2 := P_fact n ((k - 1) * m) hb
  have h3 : ((Nat.choose (n - (k - 1) * m) m : ℕ) : ℚ) * (m.factorial : ℚ)
      * (((n - k * m).factorial : ℕ) : ℚ) = (((n - (k - 1) * m).factorial : ℕ) : ℚ) := by
    have := Nat.choose_mul_factorial_mul_factorial hmb
    rw [hsub] at this
    exact_mod_cast this
  have hpa : ((-1 : ℚ)) ^ (k * m) = (-1) ^ ((k - 1) * m) * (-1) ^ m := by
    rw [hab, pow_add]
  rw [hpa] at h1
  have e2 : ((-1 : ℚ)) ^ m * (-1) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have hFa : ((((n - k * m).factorial : ℕ)) : ℚ) ≠ 0 := by positivity
  have hFb : ((((n - (k - 1) * m).factorial : ℕ)) : ℚ) ≠ 0 := by positivity
  have hmf : ((m.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hN : ((n.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hPb : P n ((k - 1) * m) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h2
    have : ((-1 : ℚ)) ^ ((k - 1) * m) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_ne_zero this hN) h2.symm
  have key : P n (k * m) * (-1) ^ m
      = ((Nat.choose (n - (k - 1) * m) m : ℕ) : ℚ) * (m.factorial : ℚ) * P n ((k - 1) * m) := by
    apply mul_right_cancel₀ hFa
    linear_combination ((-1 : ℚ) ^ m) * h1 - P n ((k - 1) * m) * h3 - h2
      + (-1 : ℚ) ^ ((k - 1) * m) * ((n.factorial : ℕ) : ℚ) * e2
  have hk' : (k : ℚ) ^ (k * m) ≠ 0 := pow_ne_zero _ hk0
  rw [eq_comm, ← mul_right_inj' hPb, ← mul_right_inj' hmf]
  field_simp
  linear_combination -key

end OMA.P247489

theorem OMA.solution : type_of% @OMA.S_oeis_a247489.main := by
  intro k n hk _
  unfold OMA.S_oeis_a247489.hyp
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' : m ≤ n / k := by
    have := Finset.mem_range.mp hm
    omega
  have hkm : k * m ≤ n := by
    have := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hm'
    rw [Nat.mul_comm]; exact this
  exact OMA.P247489.term_eq k n m hk hkm
