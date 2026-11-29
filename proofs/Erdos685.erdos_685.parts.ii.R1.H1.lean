import OMAReductions.R_Erdos685_erdos_685_parts_ii_R1

/- Take c = m. Given ε, δ pick a ≥ 2 with 1/a ≤ ε and b with 1/b ≤ δ. Then k ≤ n^(1-ε) ≤ n^(1-1/a) gives k^a ≤ n^(a-1), and H2's bound (1/b)·X ≤ δ·X (X ≥ 0 since it bounds an absolute value). -/

open Filter
open scoped ArithmeticFunction.omega

theorem OMA.solution : OMA.R_Erdos685_erdos_685_parts_ii_R1.H1 := by
  rintro ⟨m, hm1, hH⟩
  refine ⟨m, by exact_mod_cast hm1, fun ε hε δ hδ => ?_⟩
  obtain ⟨a0, ha0⟩ := exists_nat_gt (1 / ε)
  obtain ⟨b0, hb0⟩ := exists_nat_gt (1 / δ)
  set a := max a0 2 with ha
  set b := max b0 1 with hb
  have ha2 : 2 ≤ a := le_max_right _ _
  have hb1 : 1 ≤ b := le_max_right _ _
  have haR : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hae : 1 / (a : ℝ) ≤ ε := by
    rw [div_le_iff₀ haR]
    have : (a0 : ℝ) ≤ a := by exact_mod_cast le_max_left a0 2
    rw [div_lt_iff₀ hε] at ha0; nlinarith
  have hbd : 1 / (b : ℝ) ≤ δ := by
    rw [div_le_iff₀ hbR]
    have : (b0 : ℝ) ≤ b := by exact_mod_cast le_max_left b0 1
    rw [div_lt_iff₀ hδ] at hb0; nlinarith
  obtain ⟨N, hN⟩ := hH a b ha2 hb1
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn k hk1 hk2
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hk1' : Real.log (n : ℝ) ^ m ≤ (k : ℝ) := by rwa [← Real.rpow_natCast]
  have hkpow : k ^ a ≤ n ^ (a - 1) := by
    have h1 : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 - 1 / (a : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
    have h2 : (k : ℝ) ^ a ≤ ((n : ℝ) ^ (1 - 1 / (a : ℝ))) ^ a :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) (hk2.trans h1) a
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - 1 / (a : ℝ))) a, ← Real.rpow_mul (by positivity)] at h2
    have h3 : (1 - 1 / (a : ℝ)) * (a : ℝ) = ((a - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; field_simp; ring
    rw [h3, Real.rpow_natCast] at h2
    exact_mod_cast h2
  have hmain := hN n hnN k hk1' hkpow
  have hω : (ω (n.choose k) : ℝ) = ((n.choose k).primeFactors.card : ℝ) := by
    congr 1
  rw [hω]
  have hX : 0 ≤ (k : ℝ) * Erdos685.primeRecipSum k n := by
    have h0 := (abs_nonneg _).trans hmain
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h0
  exact hmain.trans (mul_le_mul_of_nonneg_right hbd hX)
