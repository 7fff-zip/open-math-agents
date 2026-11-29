import OMAStatements.S_mo_303934

open Polynomial Filter Finset OMA.S_mo_303934
open scoped Topology

private lemma necessary_upper_bound {p : ℕ[X]} {m n : ℕ} (h : GrowthData p m n) :
    (n : ℝ) ≤ (m : ℝ) * (3 / 2 : ℝ) ^ m := by
  obtain ⟨hn, hdeg, _, hp₂, hp₃⟩ := h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have heval (k : ℕ) : ((p.eval k : ℕ) : ℝ) = p.eval₂ (Nat.castRingHom ℝ) (k : ℝ) :=
    (p.eval₂_at_apply (Nat.castRingHom ℝ) k).symm
  have hsum (x : ℝ) : p.eval₂ (Nat.castRingHom ℝ) x =
      ∑ i ∈ range (m + 1), (p.coeff i : ℝ) * x ^ i := by
    rw [Polynomial.eval₂_eq_sum_range' _ (show p.natDegree < m + 1 by omega)]
    rfl
  have bound : ((p.eval 3 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) ^ m * ((p.eval 2 : ℕ) : ℝ) := by
    rw [heval 3, heval 2, hsum, hsum, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hie : i ≤ m := by simpa using Finset.mem_range.mp hi
    push_cast
    have hi' : (3 / 2 : ℝ) ^ i ≤ (3 / 2 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) hie
    calc
      (p.coeff i : ℝ) * 3 ^ i = (p.coeff i : ℝ) * (2 ^ i * (3 / 2 : ℝ) ^ i) := by
        rw [← mul_pow]
        norm_num
      _ ≤ (p.coeff i : ℝ) * (2 ^ i * (3 / 2 : ℝ) ^ m) := by gcongr
      _ = (3 / 2 : ℝ) ^ m * ((p.coeff i : ℝ) * 2 ^ i) := by ring
  apply le_of_mul_le_mul_right _ hn'
  calc
    (n : ℝ) * n = ((p.eval 3 : ℕ) : ℝ) := by rw [hp₃]; push_cast; ring
    _ ≤ (3 / 2 : ℝ) ^ m * ((p.eval 2 : ℕ) : ℝ) := bound
    _ ≤ (3 / 2 : ℝ) ^ m * ((n : ℝ) * m) := by
      gcongr
      exact_mod_cast hp₂
    _ = (m * (3 / 2 : ℝ) ^ m) * n := by ring

private lemma nat_le_exp_three_halves (m : ℕ) : (m : ℝ) ≤ (3 / 2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    by_cases hm : 2 ≤ m
    · have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
      rw [Nat.cast_succ, pow_succ]
      calc
        (m : ℝ) + 1 ≤ (m : ℝ) * (3 / 2) := by linarith
        _ ≤ (3 / 2 : ℝ)^m * (3 / 2) := by gcongr
    · interval_cases m <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_303934.main := by
  constructor
  · rintro ⟨p, m, n, hp, hlog⟩
    have hn : 0 < (n : ℝ) := by exact_mod_cast hp.1
    have hbound := necessary_upper_bound hp
    have hm : 0 < m := by
      by_contra! hn'
      have he : m = 0 := by omega
      simp [he] at hbound
      exact hp.1.ne' hbound
    have hbase : (9 / 4 : ℝ) < Real.exp 1 := by
      exact lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (9 / 4 : ℝ) ^ m < (Real.exp 1) ^ m :=
      pow_lt_pow_left₀ hbase (by norm_num) hm.ne'
    have hExp : (Real.exp 1) ^ m ≤ (n : ℝ) := by
      rw [← Real.exp_nat_mul, mul_one]
      exact (Real.le_log_iff_exp_le hn).mp hlog
    have hupper : (n : ℝ) ≤ (9 / 4 : ℝ) ^ m := calc
      (n : ℝ) ≤ (m : ℝ) * (3 / 2 : ℝ) ^ m := hbound
      _ ≤ (3 / 2 : ℝ) ^ m * (3 / 2 : ℝ) ^ m := by
        gcongr
        exact nat_le_exp_three_halves m
      _ = (9 / 4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
    exact (not_lt_of_ge (hExp.trans hupper)) hpow
  · intro b hb
    let r := b / (3 / 2 : ℝ)
    have hr : 1 < r := by dsimp [r]; linarith
    have hratio : Tendsto (fun m : ℕ => (m : ℝ) / r^m) atTop (𝓝 0) := by
      simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 hr
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hratio.eventually_lt_const (show (0 : ℝ) < 1 by norm_num))
    refine ⟨⌈(M : ℝ) * (3 / 2 : ℝ) ^ M⌉₊, ?_⟩
    intro p m n hp hlog
    have hnm := necessary_upper_bound hp
    have hm : m < M := by
      by_contra! hm'
      have hw := (div_lt_one (pow_pos (by linarith) m)).mp (hM m hm')
      have hbad : (n : ℝ) < b ^ m := calc
        (n : ℝ) ≤ (m : ℝ) * (3 / 2 : ℝ) ^ m := hnm
        _ < r ^ m * (3 / 2 : ℝ) ^ m := mul_lt_mul_of_pos_right hw (by positivity)
        _ = b ^ m := by rw [← mul_pow]; congr 1; dsimp [r]; ring
      exact (not_lt_of_ge hlog) hbad
    have hcap : (n : ℝ) ≤ (M : ℝ) * (3 / 2 : ℝ) ^ M :=
      hnm.trans (by gcongr; norm_num)
    exact_mod_cast hcap.trans (Nat.le_ceil _)
