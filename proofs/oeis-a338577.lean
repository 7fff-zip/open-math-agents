import OMAStatements.S_oeis_a338577

/-!
# OEIS A338577: Cramer's conjecture implies finiteness

AI-assisted (Claude). Credit @timlantin.

Proof sketch (following Chai Wah Wu's OEIS remark): with `a = P k`, `b = P (k+1)`,
`q = P (k+2)`, Cramer gives `b - a ≤ C (log a)^2` and `q - b ≤ C (log b)^2`. By Bertrand,
`b ≤ 2 a`, so `log b ≤ 2 log a` and `q - a ≤ 5 C (log a)^2`. Hence
`(b - a) (q - a) ≤ 5 C^2 (log a)^4 < a` for large `k`, so the index set is bounded.
-/

namespace OMA.P338577

open OMA.S_oeis_a338577

lemma step (a b q : ℕ) (C : ℝ) (ha : 2 ≤ a) (hab : a < b) (hbq : b < q) (hb2 : b ≤ 2 * a)
    (hC : 0 < C)
    (h1 : (b : ℝ) - a ≤ C * Real.log a ^ 2)
    (h2 : (q : ℝ) - b ≤ C * Real.log b ^ 2)
    (h3 : Real.log a ^ 4 ≤ 1 / (5 * C ^ 2 + 1) * a) :
    ¬ (a < (b - a) * (q - a)) := by
  obtain ⟨g1, hg1⟩ := Nat.exists_eq_add_of_le hab.le
  obtain ⟨g2, hg2⟩ := Nat.exists_eq_add_of_le hbq.le
  have e1 : b - a = g1 := by omega
  have e2 : q - a = g1 + g2 := by omega
  rw [e1, e2]
  have hbR : (b : ℝ) = a + g1 := by exact_mod_cast hg1
  have hqR : (q : ℝ) = b + g2 := by exact_mod_cast hg2
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hb2R : (b : ℝ) ≤ 2 * a := by exact_mod_cast hb2
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  have hL2 : Real.log 2 ≤ Real.log a := Real.log_le_log (by norm_num) haR
  have hL : 0 < Real.log a := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL2
  have hLb0 : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  have hLb : Real.log b ≤ 2 * Real.log a := by
    have h := Real.log_le_log (show (0 : ℝ) < b by linarith) hb2R
    rw [Real.log_mul (by norm_num) (by linarith)] at h
    linarith
  have hsb : Real.log b ^ 2 ≤ 4 * Real.log a ^ 2 := by
    have h := pow_le_pow_left₀ hLb0 hLb 2
    nlinarith
  have hg1n : (0 : ℝ) ≤ g1 := Nat.cast_nonneg _
  have hg2n : (0 : ℝ) ≤ g2 := Nat.cast_nonneg _
  have hG1 : (g1 : ℝ) ≤ C * Real.log a ^ 2 := by linarith
  have hG2 : (g2 : ℝ) ≤ 4 * (C * Real.log a ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hsb hC.le
    linarith
  have hprod : (g1 : ℝ) * (g1 + g2) ≤ (C * Real.log a ^ 2) * (5 * (C * Real.log a ^ 2)) :=
    mul_le_mul hG1 (by linarith) (by linarith) (by positivity)
  have hM : (0 : ℝ) < 5 * C ^ 2 + 1 := by positivity
  have h4 : (5 * C ^ 2 + 1) * Real.log a ^ 4 ≤ a := by
    calc (5 * C ^ 2 + 1) * Real.log a ^ 4
        ≤ (5 * C ^ 2 + 1) * (1 / (5 * C ^ 2 + 1) * a) :=
          mul_le_mul_of_nonneg_left h3 hM.le
      _ = a := by field_simp
  have hL4 : 0 < Real.log a ^ 4 := by positivity
  have hltR : (g1 : ℝ) * (g1 + g2) < a := by nlinarith
  have hlt : g1 * (g1 + g2) < a := by exact_mod_cast hltR
  omega

lemma bertrand (k : ℕ) : Nat.nth Nat.Prime (k + 1) ≤ 2 * Nat.nth Nat.Prime k := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  obtain ⟨p, hp, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime k) (Nat.prime_nth_prime k).pos.ne'
  have hpe : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  rw [← hpe] at hlt hle
  have hkj : k < Nat.count Nat.Prime p := hmono.lt_iff_lt.mp hlt
  exact (hmono.monotone hkj).trans hle

end OMA.P338577

open OMA.S_oeis_a338577 OMA.P338577 in
theorem OMA.solution : type_of% @OMA.S_oeis_a338577.main := by
  intro hcr
  obtain ⟨C, hC, hbig⟩ := Asymptotics.IsBigO.exists_pos hcr
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbig.bound
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 4)).def
    (c := 1 / (5 * C ^ 2 + 1)) (by positivity)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hlo
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  apply Set.Finite.subset (Set.finite_Iio (N + ⌈X⌉₊))
  intro k hk
  by_contra hkn
  simp only [Set.mem_Iio, not_lt] at hkn
  have hceil : ⌈X⌉₊ ≤ k := by omega
  have e1 := hN k (by omega)
  have e2 := hN (k + 1) (by omega)
  have e3 := hX (Nat.nth Nat.Prime k : ℝ) (by
    have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have h2 : (⌈X⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hceil
    have h3 : (k : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) := by
      exact_mod_cast hmono.le_apply
    linarith)
  change ‖((Nat.nth Nat.Prime (k + 1) : ℕ) : ℝ) - (Nat.nth Nat.Prime k : ℕ)‖
    ≤ C * ‖Real.log (Nat.nth Nat.Prime k : ℕ) ^ 2‖ at e1
  change ‖((Nat.nth Nat.Prime (k + 1 + 1) : ℕ) : ℝ) - (Nat.nth Nat.Prime (k + 1) : ℕ)‖
    ≤ C * ‖Real.log (Nat.nth Nat.Prime (k + 1) : ℕ) ^ 2‖ at e2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log _))] at e1 e2
  simp only [Real.norm_eq_abs, id_eq, Nat.abs_cast] at e3
  refine step (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k + 1)) (Nat.nth Nat.Prime (k + 2)) C
    (Nat.prime_nth_prime k).two_le (hmono (by omega)) (hmono (by omega)) (bertrand k) hC
    ((le_abs_self _).trans e1) ((le_abs_self _).trans e2) ((le_abs_self _).trans e3) ?_
  exact hk
