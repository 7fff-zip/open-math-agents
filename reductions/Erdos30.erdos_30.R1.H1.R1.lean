import OMAReductions.R_Erdos30_erdos_30_R1

-- Reduction Erdos30.erdos_30.R1.H1.R1 of step Erdos30.erdos_30.R1.H1
-- Credit: @Narden91

/-!
# Short-interval prime-power existence via Chebyshev's von Mangoldt function

The target step `OMA.R_Erdos30_erdos_30_R1.H1` asserts that for every `ε > 0`, eventually every
natural number `n` admits a prime power `q` with `n - n^ε ≤ q ≤ n`.

Inside `main`, we prove unconditionally:
1. The entire regime `1 ≤ ε` directly (`q = 2` is prime, and `n - n^ε ≤ 0 < 2 ≤ n` for `n ≥ 2`).
2. Exact Chebyshev prime-power witness extraction: if `∑ k ∈ Finset.Icc a b, Λ k > 0` where
   `Λ = ArithmeticFunction.vonMangoldt`, then there exists a prime power `q ∈ [a, b]`.
3. Exact Chebyshev telescoping: `∑ k ∈ Finset.Icc a b, Λ k = ψ(b) - ψ(a - 1)` for `1 ≤ a ≤ b + 1`.
4. The full regime `1/2 < ε < 1` deduced from von Koch's Riemann-Hypothesis Chebyshev error bound
   (`H1`: `|ψ(x) - x| ≤ x^(1/2 + η)` eventually for all `η > 0`).

This reduces the target cleanly to two independent analytic number theory milestones:
- `H1`: Von Koch's Chebyshev error bound `|ψ(x) - x| ≤ x^(1/2 + η)` (equivalent to RH), which
  resolves all exponents `ε > 1/2`.
- `H2`: Short-interval Chebyshev positivity `∑ k ∈ Finset.Icc ⌈n - n^ε⌉ n, Λ k > 0` for the
  sub-RH regime `0 < ε ≤ 1/2`, which is logically equivalent to the target on `(0, 1/2]`.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H1_R1

open Filter

/-- Von Koch's Chebyshev error bound (equivalent to the Riemann Hypothesis): for every `η > 0`,
eventually `|ψ(x) - x| ≤ x^(1/2 + η)`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in Filter.atTop,
    |(∑ k ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt k) - (x : ℝ)| ≤
      (x : ℝ) ^ ((1 : ℝ) / 2 + η)

/-- Sub-RH short-interval Chebyshev positivity: for every `0 < ε ≤ 1/2`, eventually the sum of
the von Mangoldt function over `[⌈n - n^ε⌉, n]` is strictly positive. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ (1 : ℝ) / 2 → ∀ᶠ n : ℕ in Filter.atTop,
    (0 : ℝ) < ∑ k ∈ Finset.Icc (Nat.ceil ((n : ℝ) - (n : ℝ) ^ ε)) n,
      ArithmeticFunction.vonMangoldt k

section Helpers

private lemma exists_primePow_of_sum_vonMangoldt_pos {a b : ℕ}
    (hpos : (0 : ℝ) < ∑ k ∈ Finset.Icc a b, ArithmeticFunction.vonMangoldt k) :
    ∃ q : ℕ, IsPrimePow q ∧ a ≤ q ∧ q ≤ b := by
  by_contra hnone
  push Not at hnone
  have hzero : ∑ k ∈ Finset.Icc a b, ArithmeticFunction.vonMangoldt k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkIcc := Finset.mem_Icc.mp hk
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun hpp =>
      absurd hkIcc.2 (not_le_of_gt (hnone k hpp hkIcc.1))
  linarith

private lemma sum_vonMangoldt_Icc_eq_sub {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 1) :
    ∑ k ∈ Finset.Icc a b, ArithmeticFunction.vonMangoldt k =
      (∑ k ∈ Finset.Icc 1 b, ArithmeticFunction.vonMangoldt k) -
      (∑ k ∈ Finset.Icc 1 (a - 1), ArithmeticFunction.vonMangoldt k) := by
  have hunion : Finset.Icc 1 b = Finset.Icc 1 (a - 1) ∪ Finset.Icc a b := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (a - 1)) (Finset.Icc a b) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := Finset.mem_Icc.mp h1
    have := Finset.mem_Icc.mp h2
    omega
  have hsum := Finset.sum_union hdisj (f := fun k => ArithmeticFunction.vonMangoldt k)
  rw [← hunion] at hsum
  linarith

private lemma target_of_eps_ge_one {ε : ℝ} (hε1 : 1 ≤ ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ q : ℕ, IsPrimePow q ∧ (n : ℝ) - (n : ℝ) ^ ε ≤ (q : ℝ) ∧ q ≤ n := by
  rw [Filter.eventually_atTop]
  refine ⟨2, fun n hn => ⟨2, Nat.prime_two.isPrimePow, ?_, hn⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ ε := by
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hn1 hε1
  norm_num
  linarith

private lemma target_of_eps_gt_half (h1 : H1) {ε : ℝ} (hε_lo : (1 : ℝ) / 2 < ε) (hε_hi : ε < 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ q : ℕ, IsPrimePow q ∧ (n : ℝ) - (n : ℝ) ^ ε ≤ (q : ℝ) ∧ q ≤ n := by
  let η : ℝ := (ε - (1 : ℝ) / 2) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hη_lt : (1 : ℝ) / 2 + η < ε := by dsimp [η]; linarith
  obtain ⟨M1, hM1⟩ := Filter.eventually_atTop.mp (h1 η hη)
  have hlim1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - ε)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - ε)).comp tendsto_natCast_atTop_atTop
  obtain ⟨L1, hL1⟩ := Filter.eventually_atTop.mp (hlim1.eventually_ge_atTop (2 : ℝ))
  have hlim2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε - ((1 : ℝ) / 2 + η))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < ε - ((1 : ℝ) / 2 + η))).comp tendsto_natCast_atTop_atTop
  obtain ⟨L2, hL2⟩ := Filter.eventually_atTop.mp (hlim2.eventually_ge_atTop (3 : ℝ))
  rw [Filter.eventually_atTop]
  refine ⟨max (max (2 * M1 + 4) L1) L2, fun n hn => ?_⟩
  have hnM : 2 * M1 + 4 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnL1 : L1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnL2 : L2 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2_pow : (2 : ℝ) * (n : ℝ) ^ ε ≤ (n : ℝ) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 - ε) := hL1 n hnL1
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn_pos.le ε)
    rw [← Real.rpow_add hn_pos, show (1 - ε) + ε = (1 : ℝ) by ring, Real.rpow_one] at hmul
    exact hmul
  have h3_pow : (3 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 + η) ≤ (n : ℝ) ^ ε := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) ^ (ε - ((1 : ℝ) / 2 + η)) := hL2 n hnL2
    have hmul := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 2 + η))
    rw [← Real.rpow_add hn_pos,
      show (ε - ((1 : ℝ) / 2 + η)) + ((1 : ℝ) / 2 + η) = ε by ring] at hmul
    exact hmul
  have hhalf_le : (n : ℝ) / 2 ≤ (n : ℝ) - (n : ℝ) ^ ε := by linarith
  have hr_nonneg : (0 : ℝ) ≤ (n : ℝ) - (n : ℝ) ^ ε := by linarith
  set c : ℕ := Nat.ceil ((n : ℝ) - (n : ℝ) ^ ε)
  have hc_ge_r : (n : ℝ) - (n : ℝ) ^ ε ≤ (c : ℝ) := Nat.le_ceil _
  have hc_lt : (c : ℝ) < (n : ℝ) - (n : ℝ) ^ ε + 1 := Nat.ceil_lt_add_one hr_nonneg
  have hc_le_n : c ≤ n := by
    refine Nat.ceil_le.mpr ?_
    have : (0 : ℝ) < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hn_pos ε
    linarith
  have hc_ge_M : M1 + 1 ≤ c := by
    have hM1_r : ((M1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * (M1 + 1) ≤ n := by omega
      have hR : (2 * (M1 + 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      push_cast
      linarith
    have hM1_c : ((M1 + 1 : ℕ) : ℝ) ≤ (c : ℝ) := hM1_r.trans (hhalf_le.trans hc_ge_r)
    exact_mod_cast hM1_c
  have hc1 : 1 ≤ c := by omega
  have hcm1_ge : M1 ≤ c - 1 := by omega
  have hcm1_le_n : c - 1 ≤ n := by omega
  have hcm1_lt_r : ((c - 1 : ℕ) : ℝ) < (n : ℝ) - (n : ℝ) ^ ε := by
    rw [Nat.cast_sub hc1, Nat.cast_one]
    linarith
  have hpsi_n := (abs_le.mp (hM1 n (by omega))).1
  have hpsi_c := (abs_le.mp (hM1 (c - 1) hcm1_ge)).2
  have hc_pow_le : ((c - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + η) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + η) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hcm1_le_n) (by positivity)
  have hsum_eq := sum_vonMangoldt_Icc_eq_sub hc1 (by omega : c ≤ n + 1)
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2 + η) := Real.rpow_pos_of_pos hn_pos _
  have hsum_pos : (0 : ℝ) < ∑ k ∈ Finset.Icc c n, ArithmeticFunction.vonMangoldt k := by
    linarith
  obtain ⟨q, hq_pp, hcq, hqn⟩ := exists_primePow_of_sum_vonMangoldt_pos hsum_pos
  have hcqR : (c : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcq
  exact ⟨q, hq_pp, hc_ge_r.trans hcqR, hqn⟩

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1.H1 := by
  intro h1 h2 ε hε
  by_cases hε1 : 1 ≤ ε
  · exact target_of_eps_ge_one hε1
  · push Not at hε1
    by_cases hε_half : (1 : ℝ) / 2 < ε
    · exact target_of_eps_gt_half h1 hε_half hε1
    · push Not at hε_half
      filter_upwards [h2 ε hε hε_half] with n hpos
      obtain ⟨q, hq_pp, hcq, hqn⟩ := exists_primePow_of_sum_vonMangoldt_pos hpos
      have hlo : (n : ℝ) - (n : ℝ) ^ ε ≤ (q : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hcq)
      exact ⟨q, hq_pp, hlo, hqn⟩

end OMA.R_Erdos30_erdos_30_R1_H1_R1
