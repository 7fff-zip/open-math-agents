import FormalConjectures.ErdosProblems.«367»

/-! Divisibility follows by comparing filtered prime exponents term by term. -/

-- Problem: Erdős Problem 367 — k ge three lower
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/367.lean:79 (declaration Erdos367.erdos_367.variants.k_ge_three_lower)
-- Credit: @philipsaint (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter

namespace OMA.E367

open Erdos367

lemma B_ge (m d : ℕ) (hm : m ≠ 0) (h : d ^ 2 ∣ m) : d ^ 2 ≤ B 2 m := by
  have hd : d ≠ 0 := fun e => hm (by simpa [e] using h)
  set f := m.factorization.filter (fun p => 2 ≤ m.factorization p) with hfdef
  have hB : B 2 m = f.prod (· ^ ·) := by
    unfold B Finsupp.prod
    rw [hfdef, Finsupp.support_filter]
    exact Finset.prod_congr rfl fun p hp => by
      beta_reduce
      rw [Finsupp.filter_apply, if_pos (Finset.mem_filter.1 hp).2]
  have hpos : 0 < B 2 m := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using (Finset.mem_filter.1 hp).1)).pos _
  have hdm := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd) hm).2 h
  have hle : (d ^ 2).factorization ≤ f := by
    intro p
    have h1 := hdm p
    rw [hfdef, Finsupp.filter_apply]
    split_ifs with hc
    · exact h1
    · rw [Nat.factorization_pow] at h1 ⊢
      simp only [Finsupp.smul_apply, smul_eq_mul] at h1 ⊢
      omega
  refine Nat.le_of_dvd hpos ?_
  rw [← Nat.prod_factorization_pow_eq_self (pow_ne_zero 2 hd), hB]
  exact Finsupp.prod_dvd_prod_of_subset_of_dvd (Finsupp.support_mono hle) fun p _ =>
    Nat.pow_dvd_pow _ (hle p)

def uv : ℕ → ℕ × ℕ
  | 0 => (3, 2)
  | s + 1 => ((uv s).1 ^ 2 + 2 * (uv s).2 ^ 2, 2 * (uv s).1 * (uv s).2)

lemma uv_prop (s : ℕ) : (uv s).1 ^ 2 = 2 * (uv s).2 ^ 2 + 1 ∧
    2 ^ (s + 1) ∣ (uv s).2 ∧ 2 * (uv s).1 ≤ 6 ^ (2 ^ s) ∧
    (uv s).2 < (uv s).1 ∧ 3 ≤ (uv s).1 := by
  induction s with
  | zero => simp [uv]
  | succ s ih =>
    obtain ⟨h1, h3, h5, h6, h7⟩ := ih
    set u := (uv s).1
    set v := (uv s).2
    obtain ⟨k, hk⟩ := h3
    refine ⟨?_, ⟨u * k, ?_⟩, ?_, ?_, ?_⟩
    · show (u ^ 2 + 2 * v ^ 2) ^ 2 = 2 * (2 * u * v) ^ 2 + 1
      zify at h1 ⊢
      linear_combination ((u : ℤ) ^ 2 - 2 * (v : ℤ) ^ 2 + 1) * h1
    · show 2 * u * v = _
      rw [hk]; ring
    · show 2 * (u ^ 2 + 2 * v ^ 2) ≤ _
      rw [pow_succ 2 s, pow_mul]
      nlinarith [Nat.pow_le_pow_left h5 2]
    · show 2 * u * v < u ^ 2 + 2 * v ^ 2
      nlinarith
    · show 3 ≤ u ^ 2 + 2 * v ^ 2
      nlinarith

end OMA.E367

theorem OMA.solution : type_of% @Erdos367.erdos_367.variants.k_ge_three_lower := by
  refine ⟨1 / 20, by norm_num, Filter.frequently_atTop.2 fun a => ?_⟩
  obtain ⟨h1, h3, h5, h6, h7⟩ := OMA.E367.uv_prop a
  set u := (OMA.E367.uv a).1
  set v := (OMA.E367.uv a).2
  set x := u + 2 * v with hx
  set y := u + v with hy
  have hxy : x ^ 2 + 1 = 2 * y ^ 2 := by rw [hx, hy]; nlinarith [h1]
  have hx9 : 9 ≤ x ^ 2 := by nlinarith
  obtain ⟨n, hn⟩ : ∃ n, x ^ 2 = n + 1 := ⟨x ^ 2 - 1, by omega⟩
  have hdiv : 2 ^ (a + 2) ∣ n := by
    have : n = 2 * (v * (3 * v + 2 * u)) := by rw [hx] at hn; nlinarith [h1]
    rw [this, pow_succ']
    exact mul_dvd_mul_left 2 (h3.mul_right _)
  have hB1 : 2 ^ (a + 1) ≤ Erdos367.B 2 n :=
    (Nat.pow_le_pow_right two_pos (by omega : a + 1 ≤ (a + 2) / 2 * 2)).trans (by
      rw [pow_mul]
      exact OMA.E367.B_ge _ _ (by omega) (by rw [← pow_mul]; exact (pow_dvd_pow 2 (by omega)).trans hdiv))
  have hB2 := OMA.E367.B_ge (n + 1) x (by omega) (by rw [hn])
  have hB3 := OMA.E367.B_ge (n + 2) y (by omega) ⟨2, by omega⟩
  refine ⟨n, (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))).trans (Nat.le_of_dvd (by omega) hdiv), ?_⟩
  simp [Finset.prod_Ico_succ_top]
  have hP := Nat.mul_le_mul (Nat.mul_le_mul hB1 hB2) hB3
  have hN : n * n ≤ x ^ 2 * (2 * y ^ 2) := Nat.mul_le_mul (by omega) (by omega)
  have hT : n ≤ (6 ^ 2 ^ a) ^ 4 := by
    have h6' : 6 ≤ 6 ^ 2 ^ a := Nat.le_self_pow (by positivity) 6
    have hx2 : x ^ 2 ≤ (3 * 6 ^ 2 ^ a) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith [Nat.mul_le_mul_left ((6 ^ 2 ^ a) ^ 2) (by nlinarith : 9 ≤ (6 ^ 2 ^ a) ^ 2)]
  have hl0 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : Real.log n ≤ 20 * 2 ^ a := by
    have h6 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    calc Real.log n ≤ Real.log (((6 : ℝ) ^ 2 ^ a) ^ 4) := Real.log_le_log (by linarith) (by exact_mod_cast hT)
      _ = 4 * 2 ^ a * Real.log 6 := by rw [Real.log_pow, Real.log_pow]; push_cast; ring
      _ ≤ _ := by nlinarith [(by positivity : (0 : ℝ) < 2 ^ a)]
  refine le_trans ?_ (by exact_mod_cast hP : ((2 ^ (a + 1) * x ^ 2 * y ^ 2 : ℕ) : ℝ) ≤ _)
  have := mul_le_mul (by exact_mod_cast hN : (n : ℝ) * n ≤ x ^ 2 * (2 * y ^ 2)) hlog (Real.log_nonneg hl0) (by positivity)
  push_cast
  rw [pow_succ (2 : ℝ) a]
  nlinarith
