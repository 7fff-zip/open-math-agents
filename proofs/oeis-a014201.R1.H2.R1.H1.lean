import OMAReductions.R_oeis_a014201_R1_H2_R1

open Asymptotics Filter

theorem OMA.solution : OMA.R_oeis_a014201_R1_H2_R1.H1 := by
  intro h ε hε _
  set k : ℕ := ⌈1 / ε⌉₊ with hk
  have hk1 : 1 ≤ k := by
    rw [hk, Nat.one_le_ceil_iff]
    positivity
  have hkε : 1 ≤ (k : ℝ) * ε := by
    have h1 : 1 / ε ≤ (k : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hε] at h1
    linarith
  obtain ⟨N, hN⟩ := h k hk1
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  set E : ℝ := (OMA.S_oeis_a014201.a n : ℝ) - 2 * (Real.pi / Real.sqrt 3) * n with hE
  have hbound := hN n hnN
  have hpos : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 4 + ε) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos, one_mul]
  by_contra hlt
  rw [not_le] at hlt
  have h4k : 4 * k ≠ 0 := by omega
  have hpow : ((n : ℝ) ^ ((1 : ℝ) / 4 + ε)) ^ (4 * k) < |E| ^ (4 * k) :=
    pow_lt_pow_left₀ hlt hpos h4k
  have hrw : ((n : ℝ) ^ ((1 : ℝ) / 4 + ε)) ^ (4 * k)
      = (n : ℝ) ^ (((1 : ℝ) / 4 + ε) * ((4 * k : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  have hrw2 : (n : ℝ) ^ (k + 4) = (n : ℝ) ^ (((k + 4 : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast]
  have hexp : (((k + 4 : ℕ) : ℝ)) ≤ ((1 : ℝ) / 4 + ε) * ((4 * k : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hmono : (n : ℝ) ^ (((k + 4 : ℕ) : ℝ))
      ≤ (n : ℝ) ^ (((1 : ℝ) / 4 + ε) * ((4 * k : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hexp
  rw [hrw] at hpow
  rw [hrw2] at hbound
  linarith
