import OMAStatements.S_oeis_a274397
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Disproof of OEIS A274397 conjecture: `lim_{k → ∞} a(k) / k = 2`

For every prime `p ≡ 4 (mod 5)`, whenever `p ∣ m` and `¬ p ^ 2 ∣ m`, multiplicativity of `σ`
gives `5 ∣ p + 1 = σ(p) ∣ σ(m)`, so `m` lies in OEIS A274397. By Dirichlet's nonvanishing
theorem and Euler products for characters mod `5`, `∑_{p ≡ 4 mod 5} 1 / p` diverges, so we may
choose a finite set `S` of primes `p ≡ 4 (mod 5)` with
`∏ p ∈ S, (1 - (p - 1) / p ^ 2) < 1 / 3`.
By CRT mod `M = ∏ p ∈ S, p ^ 2`, at least `2 / 3` of every block `[1, k * M]` belongs to A274397,
forcing `a(c * k) ≤ M * k` with `M / c < 3 / 2 < 2`, contradicting `a(k) / k → 2`.
-/

noncomputable section

namespace OMA.A274397

open Finset Filter
open scoped Classical Topology

/-! ### Part 1: Divergence of `∑_{p ≡ 4 mod 5} 1 / p` -/

private lemma norm_neg_log_one_sub_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖-Complex.log (1 - z) - z‖ ≤ 2 * ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have hsum := Complex.hasSum_taylorSeries_neg_log hz1
  have hs : Summable fun n : ℕ => z ^ n / (n : ℂ) := hsum.summable
  have hts0 := hs.tsum_eq_zero_add
  have hs1 : Summable fun n : ℕ => z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) :=
    (summable_nat_add_iff 1).mpr hs
  have hts1 := hs1.tsum_eq_zero_add
  have hts : -Complex.log (1 - z) - z =
      ∑' k : ℕ, z ^ (k + 2) / ((k + 2 : ℕ) : ℂ) := by
    rw [← hsum.tsum_eq, hts0]
    simp only [Nat.cast_zero, div_zero, zero_add, hts1, pow_one, Nat.cast_one, div_one,
      add_sub_cancel_left]
  rw [hts]
  have hdom : Summable fun k : ℕ => ‖z‖ ^ 2 * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnorm : Summable fun k : ℕ => ‖z ^ (k + 2) / ((k + 2 : ℕ) : ℂ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hk1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
    calc
      ‖z‖ ^ (k + 2) / ((k + 2 : ℕ) : ℝ)
          ≤ ‖z‖ ^ (k + 2) := div_le_self (by positivity) hk1
      _ = ‖z‖ ^ 2 * ‖z‖ ^ k := by rw [pow_add, mul_comm]
      _ ≤ ‖z‖ ^ 2 * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (by positivity)
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  have hle : (∑' k : ℕ, ‖z ^ (k + 2) / ((k + 2 : ℕ) : ℂ)‖) ≤
      ∑' k : ℕ, ‖z‖ ^ 2 * (1 / 2 : ℝ) ^ k := by
    refine hnorm.tsum_le_tsum (fun k => ?_) hdom
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hk1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
    calc
      ‖z‖ ^ (k + 2) / ((k + 2 : ℕ) : ℝ)
          ≤ ‖z‖ ^ (k + 2) := div_le_self (by positivity) hk1
      _ = ‖z‖ ^ 2 * ‖z‖ ^ k := by rw [pow_add, mul_comm]
      _ ≤ ‖z‖ ^ 2 * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (by positivity)
  refine hle.trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_two]
  ring

private lemma chi_four_sq_one (χ : DirichletCharacter ℂ 5) : χ 4 = 1 ∨ χ 4 = -1 := by
  have h4 : (4 : ZMod 5) ^ 2 = 1 := by decide
  have hsq : (χ 4) ^ 2 = 1 := by
    rw [← map_pow, h4, map_one]
  exact sq_eq_one_iff.mp hsq

private lemma re_chi_four_mul (χ : DirichletCharacter ℂ 5) (w : ℂ) :
    ((χ 4)⁻¹ * w).re = (χ 4).re * w.re := by
  rcases chi_four_sq_one χ with h | h <;> simp [h]

private lemma lfunction_one_tendsto_atTop :
    ∀ B : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ x : ℝ, 0 < x → x < δ →
        B < Real.log ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) (1 + x)‖ := by
  intro B
  have hns : ¬ Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹ := by
    intro hs
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hs)
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => by positivity),
    Filter.tendsto_atTop_atTop] at hns
  obtain ⟨N, hN⟩ := hns (5 * (Real.exp B + 1))
  have hharm : Real.exp B + 1 ≤ ∑ k ∈ Finset.range N, (5 * (k : ℝ) + 1)⁻¹ := by
    have hle : ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ)⁻¹ ≤
        5 * ∑ k ∈ Finset.range N, (5 * (k : ℝ) + 1)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hk : (5 * (k : ℝ) + 1) ≤ 5 * ((k + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hkpos : 0 < 5 * (k : ℝ) + 1 := by positivity
      calc
        ((k + 1 : ℕ) : ℝ)⁻¹ = 5 * (5 * ((k + 1 : ℕ) : ℝ))⁻¹ := by
              field_simp [show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity]
        _ ≤ 5 * (5 * (k : ℝ) + 1)⁻¹ :=
              mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) hkpos).mpr hk) (by norm_num)
    have hN' := hN N le_rfl
    linarith
  let F : ℝ → ℝ := fun x => ∑ k ∈ Finset.range N, ((5 * (k : ℝ) + 1) ^ (-(1 + x)))
  have hF_cont : Continuous F := by
    refine continuous_finsetSum _ fun k _ => ?_
    refine Continuous.rpow continuous_const (continuous_const.add continuous_id).neg ?_
    intro _; left; positivity
  have hF0 : Real.exp B < F 0 := by
    have h0 : F 0 = ∑ k ∈ Finset.range N, (5 * (k : ℝ) + 1)⁻¹ := by
      simp only [F, add_zero, Real.rpow_neg_one]
    linarith
  have hev : ∀ᶠ x in nhds (0 : ℝ), Real.exp B < F x :=
    hF_cont.continuousAt.eventually (lt_mem_nhds hF0)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_lt⟩ := hev
  refine ⟨δ, hδ, fun x hx0 hxδ => ?_⟩
  have hFx : Real.exp B < F x := hδ_lt (by simpa [Real.dist_eq, abs_of_pos hx0] using hxδ)
  have hs : 1 < ((1 : ℂ) + (x : ℂ)).re := by simp [hx0]
  have hL_eq := DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ 5) hs
  have hLsumm := DirichletCharacter.LSeriesSummable_of_one_lt_re (1 : DirichletCharacter ℂ 5) hs
  have hL_re : F x ≤ (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) (1 + x)).re := by
    rw [hL_eq, LSeries, Complex.re_tsum hLsumm]
    have hnonneg : ∀ m : ℕ, 0 ≤ (LSeries.term (fun n => (1 : DirichletCharacter ℂ 5) ↑n) (1 + x) m).re := by
      intro m
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · rw [LSeries.term_of_ne_zero hm]
        have hc : (1 : ℂ) + (x : ℂ) = (((1 + x : ℝ) : ℂ)) := by push_cast; rfl
        rw [hc, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg m)]
        by_cases hu : IsUnit (m : ZMod 5)
        · rw [MulChar.one_apply hu, one_div, ← Complex.ofReal_inv, Complex.ofReal_re]
          positivity
        · rw [MulChar.map_nonunit _ hu, zero_div, Complex.zero_re]
    have hsub : (Finset.range N).image (fun k => 5 * k + 1) ⊆ Finset.range (5 * N) := by
      intro m hm
      rw [Finset.mem_image] at hm
      rcases hm with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk ⊢
      omega
    have hinj : Set.InjOn (fun k : ℕ => 5 * k + 1) (Finset.range N) := fun a _ b _ h => by
      dsimp only at h; omega
    have hsum_img : F x = ∑ m ∈ (Finset.range N).image (fun k => 5 * k + 1),
        (LSeries.term (fun n => (1 : DirichletCharacter ℂ 5) ↑n) (1 + x) m).re := by
      rw [Finset.sum_image (fun a ha b hb => hinj ha hb)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [LSeries.term_of_ne_zero (by omega : 5 * k + 1 ≠ 0)]
      have hu : IsUnit (((5 * k + 1 : ℕ) : ZMod 5)) := by
        have hcast : ((5 * k + 1 : ℕ) : ZMod 5) = 1 := by
          rw [Nat.cast_add, Nat.cast_mul, show ((5 : ℕ) : ZMod 5) = 0 by decide, zero_mul, zero_add,
            Nat.cast_one]
        rw [hcast]
        exact isUnit_one
      have hc : (1 : ℂ) + (x : ℂ) = (((1 + x : ℝ) : ℂ)) := by push_cast; rfl
      rw [MulChar.one_apply hu, hc, ← Complex.ofReal_natCast (5 * k + 1),
        ← Complex.ofReal_cpow (Nat.cast_nonneg (5 * k + 1)), one_div, ← Complex.ofReal_inv,
        Complex.ofReal_re, Real.rpow_neg (by positivity)]
      push_cast
      rfl
    have hre_summ : Summable fun m : ℕ =>
        (LSeries.term (fun n => (1 : DirichletCharacter ℂ 5) ↑n) (1 + x) m).re :=
      Complex.reCLM.summable hLsumm
    calc
      F x = ∑ m ∈ (Finset.range N).image (fun k => 5 * k + 1),
              (LSeries.term (fun n => (1 : DirichletCharacter ℂ 5) ↑n) (1 + x) m).re := hsum_img
      _ ≤ ∑ m ∈ Finset.range (5 * N),
              (LSeries.term (fun n => (1 : DirichletCharacter ℂ 5) ↑n) (1 + x) m).re :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hnonneg m
      _ ≤ ∑' m : ℕ, (LSeries.term (fun n => (1 : DirichletCharacter ℂ 5) ↑n) (1 + x) m).re :=
            hre_summ.sum_le_tsum (Finset.range (5 * N)) fun m _ => hnonneg m
  have hnorm_gt : Real.exp B < ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) (1 + x)‖ :=
    lt_of_lt_of_le hFx (hL_re.trans (Complex.re_le_norm _))
  exact (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos B) hnorm_gt)).mpr hnorm_gt

private lemma not_summable_primes_mod_five_four :
    ¬ Summable fun p : Nat.Primes => if (p : ZMod 5) = 4 then (1 : ℝ) / (p : ℝ) else 0 := by
  intro hSumm
  let g : Nat.Primes → ℝ := fun p => if (p : ZMod 5) = 4 then (1 : ℝ) / (p : ℝ) else 0
  have hp2_summ : Summable fun p : Nat.Primes => (p : ℝ) ^ (-2 : ℝ) :=
    Nat.Primes.summable_rpow.mpr (by norm_num)
  let C_rem : ℝ := 4 * (∑' p : Nat.Primes, g p) +
      ((Finset.univ : Finset (DirichletCharacter ℂ 5)).card : ℝ) * 2 *
        ∑' p : Nat.Primes, (p : ℝ) ^ (-2 : ℝ)
  have hupper : ∀ x : ℝ, 0 < x →
      ∑ χ : DirichletCharacter ℂ 5, (χ 4).re *
          Real.log ‖DirichletCharacter.LFunction χ (1 + x)‖ ≤ C_rem := by
    intro x hx
    have hs : 1 < ((1 : ℂ) + (x : ℂ)).re := by simp [hx]
    have hlog_eq : ∀ χ : DirichletCharacter ℂ 5,
        Real.log ‖DirichletCharacter.LFunction χ (1 + x)‖ =
          ∑' p : Nat.Primes, (-Complex.log (1 - χ p * (p : ℂ) ^ (-((1 : ℂ) + x)))).re := by
      intro χ
      have heul := DirichletCharacter.LSeries_eulerProduct_exp_log χ hs
      rw [← DirichletCharacter.LFunction_eq_LSeries χ hs] at heul
      have hnorm := congrArg (fun w : ℂ => ‖w‖) heul
      rw [Complex.norm_exp,
        Complex.re_tsum (DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow χ hs)] at hnorm
      rw [← hnorm, Real.log_exp]
    have hmul_eq : ∀ χ : DirichletCharacter ℂ 5,
        (χ 4).re * ∑' p : Nat.Primes, (-Complex.log (1 - χ p * (p : ℂ) ^ (-((1 : ℂ) + x)))).re =
          ∑' p : Nat.Primes,
            ((χ 4)⁻¹ * (-Complex.log (1 - χ p * (p : ℂ) ^ (-((1 : ℂ) + x))))).re := by
      intro χ
      rw [← tsum_mul_left]
      exact tsum_congr fun p => (re_chi_four_mul χ _).symm
    have hterm_summ : ∀ χ : DirichletCharacter ℂ 5, Summable fun p : Nat.Primes =>
        ((χ 4)⁻¹ * (-Complex.log (1 - χ p * (p : ℂ) ^ (-((1 : ℂ) + x))))).re := by
      intro χ
      have hs1 := (Complex.reCLM.summable
        (DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow χ hs)).mul_left (χ 4).re
      change Summable fun p : Nat.Primes =>
        (χ 4).re * (-Complex.log (1 - χ p * (p : ℂ) ^ (-((1 : ℂ) + x)))).re at hs1
      exact hs1.congr fun p => (re_chi_four_mul χ _).symm
    simp_rw [hlog_eq, hmul_eq]
    rw [← Summable.tsum_finsetSum (fun χ _ => hterm_summ χ)]
    have hdom_summ : Summable fun p : Nat.Primes =>
        4 * g p + ((Finset.univ : Finset (DirichletCharacter ℂ 5)).card : ℝ) * 2 * (p : ℝ) ^ (-2 : ℝ) :=
      (hSumm.mul_left 4).add (hp2_summ.mul_left _)
    have hp_bound : ∀ p : Nat.Primes,
        (∑ χ : DirichletCharacter ℂ 5,
          ((χ 4)⁻¹ * (-Complex.log (1 - χ p * (p : ℂ) ^ (-((1 : ℂ) + x))))).re) ≤
          4 * g p + ((Finset.univ : Finset (DirichletCharacter ℂ 5)).card : ℝ) * 2 * (p : ℝ) ^ (-2 : ℝ) := by
      intro p
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
      have hpow_le : (p : ℝ) ^ (-(1 + x)) ≤ (p : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hsplit : ∀ χ : DirichletCharacter ℂ 5,
          ((χ 4)⁻¹ * (-Complex.log (1 - χ p * (p : ℂ) ^ (-((1 : ℂ) + x))))).re =
            ((χ 4)⁻¹ * χ p).re * (p : ℝ) ^ (-(1 + x)) +
              ((χ 4)⁻¹ * (-Complex.log (1 - χ p * (p : ℂ) ^ (-((1 : ℂ) + x))) -
                χ p * (p : ℂ) ^ (-((1 : ℂ) + x)))).re := by
        intro χ
        have hcpow : (p : ℂ) ^ (-((1 : ℂ) + x)) = (((p : ℝ) ^ (-(1 + x)) : ℝ) : ℂ) := by
          have hc : -((1 : ℂ) + (x : ℂ)) = ((-(1 + x) : ℝ) : ℂ) := by push_cast; rfl
          have hp_c : (p : ℂ) = ((p : ℝ) : ℂ) := by push_cast; rfl
          rw [hc, hp_c, ← Complex.ofReal_cpow (le_of_lt hp_pos)]
        have heq_c : ((χ 4)⁻¹ * (-Complex.log (1 - χ p * (p : ℂ) ^ (-((1 : ℂ) + x))))) =
            ((χ 4)⁻¹ * χ p) * (((p : ℝ) ^ (-(1 + x)) : ℝ) : ℂ) +
              (χ 4)⁻¹ * (-Complex.log (1 - χ p * (p : ℂ) ^ (-((1 : ℂ) + x))) -
                χ p * (p : ℂ) ^ (-((1 : ℂ) + x))) := by
          rw [← hcpow]; ring
        rw [heq_c, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]
      have hsum_main : (∑ χ : DirichletCharacter ℂ 5, ((χ 4)⁻¹ * χ p).re * (p : ℝ) ^ (-(1 + x))) =
          (if (p : ZMod 5) = 4 then (4 : ℝ) else 0) * (p : ℝ) ^ (-(1 + x)) := by
        rw [← Finset.sum_mul]
        congr 1
        let b : ZMod 5 := (p.val : ZMod 5)
        have hinv4 : ∀ χ : DirichletCharacter ℂ 5, (χ 4)⁻¹ = χ (4 : ZMod 5)⁻¹ := fun χ => by
          have h4inv : (4 : ZMod 5)⁻¹ * 4 = 1 := ZMod.inv_mul_of_unit 4 (by decide)
          have hmul : χ (4 : ZMod 5)⁻¹ * χ 4 = 1 := by rw [← map_mul, h4inv, map_one]
          exact (eq_inv_of_mul_eq_one_left hmul).symm
        have hre_sum : (∑ χ : DirichletCharacter ℂ 5, ((χ 4)⁻¹ * χ p).re) =
            (∑ χ : DirichletCharacter ℂ 5, χ (4 : ZMod 5)⁻¹ * χ b).re := by
          simp_rw [hinv4]
          rw [← Complex.re_sum]
        have hchar := DirichletCharacter.sum_char_inv_mul_char_eq ℂ
          (by decide : IsUnit (4 : ZMod 5)) b
        rw [hre_sum, hchar]
        by_cases hp4 : (p : ZMod 5) = 4
        · have hp4' : (4 : ZMod 5) = b := hp4.symm
          rw [if_pos hp4', if_pos hp4]
          norm_num [show (5 : ℕ).totient = 4 by decide]
        · have hp4' : (4 : ZMod 5) ≠ b := fun h => hp4 h.symm
          rw [if_neg hp4', if_neg hp4, Complex.zero_re]
      have hmain_le : (if (p : ZMod 5) = 4 then (4 : ℝ) else 0) * (p : ℝ) ^ (-(1 + x)) ≤ 4 * g p := by
        dsimp only [g]
        split_ifs with hp4
        · rw [one_div]; exact mul_le_mul_of_nonneg_left hpow_le (by norm_num)
        · norm_num
      have hrem_le : ∀ χ : DirichletCharacter ℂ 5,
          ((χ 4)⁻¹ * (-Complex.log (1 - χ p * (p : ℂ) ^ (-((1 : ℂ) + x))) -
            χ p * (p : ℂ) ^ (-((1 : ℂ) + x)))).re ≤ 2 * (p : ℝ) ^ (-2 : ℝ) := by
        intro χ
        have hzn : ‖χ p * (p : ℂ) ^ (-((1 : ℂ) + x))‖ ≤ (p : ℝ)⁻¹ := by
          have hcpow_n : ‖(p : ℂ) ^ (-((1 : ℂ) + x))‖ = (p : ℝ) ^ (-(1 + x)) := by
            have hc : -((1 : ℂ) + (x : ℂ)) = ((-(1 + x) : ℝ) : ℂ) := by push_cast; rfl
            have hp_c : (p : ℂ) = ((p : ℝ) : ℂ) := by push_cast; rfl
            rw [hc, hp_c, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
            simp
          rw [norm_mul, hcpow_n]
          exact (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)).trans hpow_le
        have hz12 : ‖χ p * (p : ℂ) ^ (-((1 : ℂ) + x))‖ ≤ 1 / 2 :=
          hzn.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) hp_ge2)
        have hχ4_n : ‖(χ 4)⁻¹‖ = 1 := by
          rcases chi_four_sq_one χ with h | h <;> simp [h]
        have hpow2 : (p : ℝ)⁻¹ ^ 2 = (p : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_two, ← Real.rpow_neg_one, ← Real.rpow_mul (le_of_lt hp_pos)]
          norm_num
        calc
          ((χ 4)⁻¹ * (-Complex.log (1 - χ p * (p : ℂ) ^ (-((1 : ℂ) + x))) -
              χ p * (p : ℂ) ^ (-((1 : ℂ) + x)))).re
              ≤ ‖(χ 4)⁻¹ * (-Complex.log (1 - χ p * (p : ℂ) ^ (-((1 : ℂ) + x))) -
                  χ p * (p : ℂ) ^ (-((1 : ℂ) + x)))‖ := Complex.re_le_norm _
          _ = ‖-Complex.log (1 - χ p * (p : ℂ) ^ (-((1 : ℂ) + x))) -
                  χ p * (p : ℂ) ^ (-((1 : ℂ) + x))‖ := by rw [norm_mul, hχ4_n, one_mul]
          _ ≤ 2 * ‖χ p * (p : ℂ) ^ (-((1 : ℂ) + x))‖ ^ 2 := norm_neg_log_one_sub_sub_le hz12
          _ ≤ 2 * (p : ℝ)⁻¹ ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzn 2) (by norm_num)
          _ = 2 * (p : ℝ) ^ (-2 : ℝ) := by rw [hpow2]
      simp_rw [hsplit, Finset.sum_add_distrib, hsum_main]
      have hsum_rem : (∑ χ : DirichletCharacter ℂ 5,
          ((χ 4)⁻¹ * (-Complex.log (1 - χ p * (p : ℂ) ^ (-((1 : ℂ) + x))) -
            χ p * (p : ℂ) ^ (-((1 : ℂ) + x)))).re) ≤
          ((Finset.univ : Finset (DirichletCharacter ℂ 5)).card : ℝ) * (2 * (p : ℝ) ^ (-2 : ℝ)) := by
        calc
          _ ≤ ∑ _χ : DirichletCharacter ℂ 5, 2 * (p : ℝ) ^ (-2 : ℝ) :=
                Finset.sum_le_sum fun χ _ => hrem_le χ
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      linarith
    have hts_summ : Summable fun p : Nat.Primes =>
        ∑ χ : DirichletCharacter ℂ 5,
          ((χ 4)⁻¹ * (-Complex.log (1 - χ p * (p : ℂ) ^ (-((1 : ℂ) + x))))).re :=
      summable_sum fun χ _ => hterm_summ χ
    refine (hts_summ.tsum_le_tsum hp_bound hdom_summ).trans_eq ?_
    rw [Summable.tsum_add (hSumm.mul_left 4) (hp2_summ.mul_left _), tsum_mul_left, tsum_mul_left]
  have hχ_near : ∀ χ : DirichletCharacter ℂ 5, χ ≠ 1 →
      ∃ δ B : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ →
        B ≤ (χ 4).re * Real.log ‖DirichletCharacter.LFunction χ (1 + x)‖ := by
    intro χ hχ
    have hne : DirichletCharacter.LFunction χ 1 ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simp)
    have hcont : ContinuousAt
        (fun x : ℝ => (χ 4).re * Real.log ‖DirichletCharacter.LFunction χ (1 + (x : ℂ))‖) 0 := by
      refine ContinuousAt.mul continuousAt_const ?_
      refine ContinuousAt.log ?_ (by simpa using norm_ne_zero_iff.mpr hne)
      exact ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
        (continuous_const.add Complex.continuous_ofReal)).norm.continuousAt
    let B := (χ 4).re * Real.log ‖DirichletCharacter.LFunction χ 1‖ - 1
    have hB_lt : B < (χ 4).re * Real.log ‖DirichletCharacter.LFunction χ (1 + ((0 : ℝ) : ℂ))‖ := by
      dsimp only [B]
      rw [Complex.ofReal_zero, add_zero]
      linarith
    have hev : ∀ᶠ x : ℝ in nhds 0,
        B < (χ 4).re * Real.log ‖DirichletCharacter.LFunction χ (1 + (x : ℂ))‖ :=
      hcont.eventually (lt_mem_nhds hB_lt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_lt⟩ := hev
    exact ⟨δ, B, hδ, fun x hx0 hxδ =>
      le_of_lt (hδ_lt (by simpa [Real.dist_eq, abs_of_pos hx0] using hxδ))⟩
  choose δχ Bχ hδχ_pos hBχ using hχ_near
  let S_nontriv : Finset (DirichletCharacter ℂ 5) := ({1} : Finset (DirichletCharacter ℂ 5))ᶜ
  let B_other : ℝ := ∑ χ ∈ S_nontriv, (if h : χ ≠ 1 then Bχ χ h else 0)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := lfunction_one_tendsto_atTop (C_rem - B_other + 1)
  let δ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun χ : DirichletCharacter ℂ 5 => if h : χ ≠ 1 then δχ χ h else 1)
  have hδ_min_pos : 0 < δ_min := by
    rw [Finset.lt_inf'_iff]
    intro χ _
    split_ifs with h
    · exact hδχ_pos χ h
    · norm_num
  let x : ℝ := min δ₁ δ_min / 2
  have hx_pos : 0 < x := by positivity
  have h_one : C_rem - B_other + 1 <
      ((1 : DirichletCharacter ℂ 5) 4).re *
        Real.log ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) (1 + x)‖ := by
    have h14 : ((1 : DirichletCharacter ℂ 5) 4).re = 1 := by
      rw [MulChar.one_apply (by decide : IsUnit (4 : ZMod 5)), Complex.one_re]
    rw [h14, one_mul]
    exact hδ₁ x hx_pos (lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ_min_pos)) (min_le_left _ _))
  have h_others : B_other ≤ ∑ χ ∈ S_nontriv,
      (χ 4).re * Real.log ‖DirichletCharacter.LFunction χ (1 + x)‖ := by
    refine Finset.sum_le_sum fun χ hχ => ?_
    have hne : χ ≠ 1 := by simpa [S_nontriv] using hχ
    rw [dif_pos hne]
    have hle_min : δ_min ≤ δχ χ hne := by
      have hle := Finset.inf'_le
        (fun c : DirichletCharacter ℂ 5 => if h : c ≠ 1 then δχ c h else 1) (Finset.mem_univ χ)
      rwa [dif_pos hne] at hle
    have hx_χ : x < δχ χ hne :=
      lt_of_lt_of_le (half_lt_self (lt_min hδ₁_pos hδ_min_pos)) ((min_le_right _ _).trans hle_min)
    exact hBχ χ hne x hx_pos hx_χ
  have hsplit : ∑ χ : DirichletCharacter ℂ 5,
      (χ 4).re * Real.log ‖DirichletCharacter.LFunction χ (1 + x)‖ =
      ((1 : DirichletCharacter ℂ 5) 4).re *
          Real.log ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 5) (1 + x)‖ +
        ∑ χ ∈ S_nontriv, (χ 4).re * Real.log ‖DirichletCharacter.LFunction χ (1 + x)‖ :=
    Fintype.sum_eq_add_sum_compl 1 _
  have hup := hupper x hx_pos
  linarith

private lemma exists_finset_primes_mod_five_four_prod_lt :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 5 = 4) ∧
      ∏ p ∈ S, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) < 1 / 3 := by
  let g : Nat.Primes → ℝ := fun p => if (p : ZMod 5) = 4 then (1 : ℝ) / (p : ℝ) else 0
  have hbig : ∃ s : Finset Nat.Primes, 4 < ∑ p ∈ s, g p := by
    by_contra! hle
    exact not_summable_primes_mod_five_four (summable_of_sum_le (fun p => by
      dsimp only [g]; split_ifs <;> positivity) hle)
  obtain ⟨s, hs⟩ := hbig
  let s' := s.filter (fun p : Nat.Primes => (p : ZMod 5) = 4)
  let S := s'.image (fun p : Nat.Primes => (p : ℕ))
  have hS_prop : ∀ p ∈ S, p.Prime ∧ p % 5 = 4 := by
    intro p hp
    dsimp only [S] at hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hq' := (Finset.mem_filter.mp hq).2
    refine ⟨q.prop, ?_⟩
    have hval := congrArg ZMod.val hq'
    rwa [ZMod.val_natCast, show (4 : ZMod 5).val = 4 by decide] at hval
  have hS_sum : 4 < ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
    have hinj : Set.InjOn (fun p : Nat.Primes => (p : ℕ)) (s' : Set Nat.Primes) :=
      fun _ _ _ _ h => Subtype.ext h
    have himg : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) = ∑ q ∈ s', (1 : ℝ) / (q : ℝ) :=
      Finset.sum_image (fun a ha b hb => hinj ha hb)
    have hfilt : ∑ q ∈ s', (1 : ℝ) / (q : ℝ) = ∑ q ∈ s, g q := by
      rw [← Finset.sum_filter (p := fun q : Nat.Primes => (q : ZMod 5) = 4)
        (f := fun q : Nat.Primes => (1 : ℝ) / (q : ℝ))]
    linarith
  have hprod_le : ∏ p ∈ S, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) ≤
      Real.exp (- ∑ p ∈ S, ((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
    have h1 : ∀ p ∈ S, 0 ≤ 1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2 := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS_prop p hp).1.two_le
      rw [sub_nonneg, div_le_one (by positivity)]
      nlinarith
    have h2 : ∀ p ∈ S, 1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2 ≤ Real.exp (-(((p : ℝ) - 1) / (p : ℝ) ^ 2)) := by
      intro p _
      linarith [Real.add_one_le_exp (-(((p : ℝ) - 1) / (p : ℝ) ^ 2))]
    calc
      ∏ p ∈ S, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2)
          ≤ ∏ p ∈ S, Real.exp (-(((p : ℝ) - 1) / (p : ℝ) ^ 2)) :=
            Finset.prod_le_prod h1 h2
      _ = Real.exp (- ∑ p ∈ S, ((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
            rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hsum_cmp : 2 < ∑ p ∈ S, ((p : ℝ) - 1) / (p : ℝ) ^ 2 := by
    have hterm : ∀ p ∈ S, (1 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)) ≤ ((p : ℝ) - 1) / (p : ℝ) ^ 2 := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS_prop p hp).1.two_le
      have h1 : (p : ℝ) ≤ 2 * ((p : ℝ) - 1) := by linarith
      calc
        (1 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)) = (p : ℝ) / (2 * (p : ℝ) ^ 2) := by
          field_simp [show (p : ℝ) ≠ 0 by positivity]
        _ ≤ (2 * ((p : ℝ) - 1)) / (2 * (p : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right h1 (by positivity)
        _ = ((p : ℝ) - 1) / (p : ℝ) ^ 2 := by
          field_simp [show (p : ℝ) ≠ 0 by positivity]
    calc
      (2 : ℝ) = (1 / 2 : ℝ) * 4 := by norm_num
      _ < (1 / 2 : ℝ) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by linarith
      _ = ∑ p ∈ S, (1 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ S, ((p : ℝ) - 1) / (p : ℝ) ^ 2 := Finset.sum_le_sum hterm
  have hexp_lt : Real.exp (- ∑ p ∈ S, ((p : ℝ) - 1) / (p : ℝ) ^ 2) < 1 / 3 := by
    have hexp2 : (3 : ℝ) < Real.exp 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have hrec : Real.exp (-2 : ℝ) < 1 / 3 := by
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (Real.exp_pos 2) (by norm_num)).mpr hexp2
    exact (Real.exp_lt_exp.mpr (by linarith)).trans hrec
  exact ⟨S, hS_prop, hprod_le.trans_lt hexp_lt⟩

/-! ### Part 2: Exact prime-power criterion for `5 ∣ σ(m)` -/

private lemma isTerm_of_prime_mod_five_four_exact_dvd {p m : ℕ}
    (hp : p.Prime) (hp5 : p % 5 = 4) (hpm : p ∣ m) (hp2m : ¬ p ^ 2 ∣ m) :
    OMA.S_oeis_a274397.isTerm m := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact absurd (dvd_zero (p ^ 2)) hp2m
    · exact hpos
  obtain ⟨b, rfl⟩ := hpm
  have hpb : ¬ p ∣ b := fun hd => hp2m (by
    obtain ⟨c, rfl⟩ := hd
    exact ⟨c, by ring⟩)
  have hcop : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hpb
  have hmult := ArithmeticFunction.isMultiplicative_sigma (k := 1) |>.map_mul_of_coprime hcop
  have hsig_p : ArithmeticFunction.sigma 1 p = p + 1 := by
    have h1 := ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := 1) hp
    simpa [Finset.sum_range_succ, add_comm] using h1
  have h5 : 5 ∣ p + 1 := by omega
  refine ⟨hm0, ?_⟩
  rw [hmult, hsig_p]
  exact dvd_mul_of_dvd_left h5 _

/-! ### Part 3: CRT residue counting -/

private noncomputable def modProd (S : Finset ℕ) : ℕ := ∏ p ∈ S, p ^ 2

private def uncovered (S : Finset ℕ) (r : ℕ) : Prop :=
  ∀ p ∈ S, ¬ (p ∣ r ∧ ¬ p ^ 2 ∣ r)

private lemma modProd_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : 0 < modProd S :=
  Finset.prod_pos fun p hp => pow_pos (hS p hp).pos 2

private lemma dvd_mod_iff_of_dvd {d M r : ℕ} (hd : d ∣ M) : d ∣ r ↔ d ∣ r % M := by
  have hdiv : d ∣ M * (r / M) := hd.mul_right (r / M)
  conv_lhs => rw [← Nat.div_add_mod r M]
  exact Nat.dvd_add_right hdiv

private lemma uncovered_mod_iff {S : Finset ℕ} (r : ℕ) :
    uncovered S r ↔ uncovered S (r % modProd S) := by
  refine forall₂_congr fun p hp => ?_
  have hp2M : p ^ 2 ∣ modProd S := Finset.dvd_prod_of_mem _ hp
  have hpM : p ∣ modProd S := dvd_trans ⟨p, by ring⟩ hp2M
  rw [← dvd_mod_iff_of_dvd hpM, ← dvd_mod_iff_of_dvd hp2M]

private lemma uncovered_count_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ((Finset.range (modProd S)).filter (uncovered S)).card = ∏ p ∈ S, (p ^ 2 - (p - 1)) := by
  induction S using Finset.induction with
  | empty =>
    unfold uncovered
    simp [modProd]
  | @insert q S hqS ih =>
    have hq_prime : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have ih' := ih hS'
    have hM_pos : 0 < modProd S := modProd_pos hS'
    have hq_pos : 0 < q ^ 2 := pow_pos hq_prime.pos 2
    have hcop : Nat.Coprime (q ^ 2) (modProd S) := by
      refine Nat.Coprime.pow_left 2 (Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow_right 2 ?_)
      exact (hq_prime.coprime_iff_not_dvd).mpr fun hdvd =>
        hqS ((Nat.prime_dvd_prime_iff_eq hq_prime (hS' p hp)).mp hdvd ▸ hp)
    have hM_ins : modProd (insert q S) = q ^ 2 * modProd S := Finset.prod_insert hqS
    let e := ZMod.chineseRemainder hcop
    have : NeZero (q ^ 2 * modProd S) := ⟨Nat.ne_of_gt (mul_pos hq_pos hM_pos)⟩
    have : NeZero (q ^ 2) := ⟨Nat.ne_of_gt hq_pos⟩
    have : NeZero (modProd S) := ⟨Nat.ne_of_gt hM_pos⟩
    have hsingle : ((Finset.range (q ^ 2)).filter (fun u => ¬ (q ∣ u ∧ ¬ q ^ 2 ∣ u))).card =
        q ^ 2 - (q - 1) := by
      have hbad : ((Finset.range (q ^ 2)).filter (fun u => q ∣ u ∧ ¬ q ^ 2 ∣ u)).card = q - 1 := by
        rw [← Nat.card_Ico 1 q]
        refine Finset.card_bij (fun u _ => u / q) (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ h => ?_)
          (fun j hj => ?_)
        · have hu' := Finset.mem_filter.mp hu
          have hlt := Finset.mem_range.mp hu'.1
          have hq0 : u ≠ 0 := fun h0 => hu'.2.2 (h0 ▸ dvd_zero _)
          have hqu : q ≤ u := Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hu'.2.1
          rw [Finset.mem_Ico]
          exact ⟨Nat.div_pos hqu hq_prime.pos,
            (Nat.div_lt_iff_lt_mul hq_prime.pos).mpr (by rw [← sq]; exact hlt)⟩
        · have h1 := (Finset.mem_filter.mp hu₁).2.1
          have h2 := (Finset.mem_filter.mp hu₂).2.1
          rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, h]
        · rw [Finset.mem_Ico] at hj
          refine ⟨q * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨j, rfl⟩, ?_⟩, ?_⟩
          · rw [sq]; exact Nat.mul_lt_mul_of_pos_left hj.2 hq_prime.pos
          · intro hq2
            rw [sq] at hq2
            have hjq : q ∣ j := (mul_dvd_mul_iff_left hq_prime.ne_zero).mp hq2
            have : q ≤ j := Nat.le_of_dvd hj.1 hjq
            omega
          · exact Nat.mul_div_cancel_left j hq_prime.pos
      have hpart := Finset.card_filter_add_card_filter_not
        (s := Finset.range (q ^ 2)) (p := fun u => q ∣ u ∧ ¬ q ^ 2 ∣ u)
      rw [Finset.card_range, hbad] at hpart
      omega
    have hbij : ((Finset.range (q ^ 2 * modProd S)).filter (uncovered (insert q S))).card =
        ((Finset.range (q ^ 2)).filter (fun u => ¬ (q ∣ u ∧ ¬ q ^ 2 ∣ u))).card *
          ((Finset.range (modProd S)).filter (uncovered S)).card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun r _ => (r % q ^ 2, r % modProd S))
        (fun r hr => ?_) (fun r₁ hr₁ r₂ hr₂ h => ?_) (fun ⟨u, v⟩ huv => ?_)
      · have hr' := Finset.mem_filter.mp hr
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
          Finset.mem_range, Finset.mem_range]
        refine ⟨⟨Nat.mod_lt r hq_pos, ?_⟩, ⟨Nat.mod_lt r hM_pos, ?_⟩⟩
        · have hq_unc := hr'.2 q (Finset.mem_insert_self q S)
          rwa [← dvd_mod_iff_of_dvd (dvd_mul_left q q |>.trans (by rw [← sq])),
            ← dvd_mod_iff_of_dvd (dvd_refl (q ^ 2))]
        · refine (uncovered_mod_iff r).mp fun p hp => hr'.2 p (Finset.mem_insert_of_mem hp)
      · have hr₁_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
        have hr₂_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
        have hfst : e (r₁ : ZMod (q ^ 2 * modProd S)) = e (r₂ : ZMod (q ^ 2 * modProd S)) := by
          ext
          · have h1 := congrArg Prod.fst (map_natCast e r₁)
            have h2 := congrArg Prod.fst (map_natCast e r₂)
            rw [h1, h2]
            change (r₁ : ZMod (q ^ 2)) = (r₂ : ZMod (q ^ 2))
            rw [← ZMod.natCast_mod r₁ (q ^ 2), ← ZMod.natCast_mod r₂ (q ^ 2), (Prod.mk.inj h).1]
          · have h1 := congrArg Prod.snd (map_natCast e r₁)
            have h2 := congrArg Prod.snd (map_natCast e r₂)
            rw [h1, h2]
            change (r₁ : ZMod (modProd S)) = (r₂ : ZMod (modProd S))
            rw [← ZMod.natCast_mod r₁ (modProd S), ← ZMod.natCast_mod r₂ (modProd S),
              (Prod.mk.inj h).2]
        have hZ : (r₁ : ZMod (q ^ 2 * modProd S)) = (r₂ : ZMod (q ^ 2 * modProd S)) := e.injective hfst
        have hval := congrArg ZMod.val hZ
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hr₂_lt] at hval
        exact hval
      · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
          Finset.mem_range, Finset.mem_range] at huv
        let x : ZMod (q ^ 2 * modProd S) := e.symm ((u : ZMod (q ^ 2)), (v : ZMod (modProd S)))
        let r : ℕ := x.val
        have hr_lt : r < q ^ 2 * modProd S := ZMod.val_lt x
        have he_x : e (r : ZMod (q ^ 2 * modProd S)) = ((u : ZMod (q ^ 2)), (v : ZMod (modProd S))) := by
          dsimp only [r]
          rw [ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply]
        have hru : r % q ^ 2 = u := by
          have h1 := congrArg Prod.fst (map_natCast e r)
          have h2 := congrArg Prod.fst he_x
          dsimp at h1 h2
          have hzu : (r : ZMod (q ^ 2)) = (u : ZMod (q ^ 2)) := h1.symm.trans h2
          have hval := congrArg ZMod.val hzu
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt huv.1.1] at hval
          exact hval
        have hrv : r % modProd S = v := by
          have h1 := congrArg Prod.snd (map_natCast e r)
          have h2 := congrArg Prod.snd he_x
          dsimp at h1 h2
          have hzv : (r : ZMod (modProd S)) = (v : ZMod (modProd S)) := h1.symm.trans h2
          have hval := congrArg ZMod.val hzv
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt huv.2.1] at hval
          exact hval
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, fun p hp => ?_⟩,
          Prod.ext hru hrv⟩
        rcases Finset.mem_insert.mp hp with hpq | hpS
        · subst hpq
          have hp_dvd : p ∣ r ↔ p ∣ u := by
            rw [← hru]; exact dvd_mod_iff_of_dvd ⟨p, by ring⟩
          have hp2_dvd : p ^ 2 ∣ r ↔ p ^ 2 ∣ u := by
            rw [← hru]; exact dvd_mod_iff_of_dvd (dvd_refl _)
          rw [hp_dvd, hp2_dvd]
          exact huv.1.2
        · have hunc := (uncovered_mod_iff r).mpr (by rw [hrv]; exact huv.2.2)
          exact hunc p hpS
    rw [hM_ins, hbij, hsingle, ih', Finset.prod_insert hqS]

private lemma block_uncovered_card_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (k : ℕ) :
    ((Finset.Icc 1 (k * modProd S)).filter (uncovered S)).card ≤
      k * ((Finset.range (modProd S)).filter (uncovered S)).card := by
  have hM_pos : 0 < modProd S := modProd_pos hS
  conv_rhs => rw [← Finset.card_range k, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun m => ((m - 1) / modProd S, m % modProd S)) (fun m hm => ?_) (fun m₁ hm₁ m₂ hm₂ h => ?_)
  · have hm' := Finset.mem_filter.mp hm
    have hIcc := Finset.mem_Icc.mp hm'.1
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
    refine ⟨(Nat.div_lt_iff_lt_mul hM_pos).mpr (by omega), Nat.mod_lt m hM_pos,
      (uncovered_mod_iff m).mp hm'.2⟩
  · have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1
    have hq : (m₁ - 1) / modProd S = (m₂ - 1) / modProd S := (Prod.mk.inj h).1
    have hr : m₁ % modProd S = m₂ % modProd S := (Prod.mk.inj h).2
    let r₁ := (m₁ - 1) % modProd S
    let r₂ := (m₂ - 1) % modProd S
    have hr₁_lt : r₁ < modProd S := Nat.mod_lt (m₁ - 1) hM_pos
    have hr₂_lt : r₂ < modProd S := Nat.mod_lt (m₂ - 1) hM_pos
    have hm₁_eq : m₁ = modProd S * ((m₁ - 1) / modProd S) + (r₁ + 1) := by
      have hd := Nat.div_add_mod (m₁ - 1) (modProd S)
      omega
    have hm₂_eq : m₂ = modProd S * ((m₂ - 1) / modProd S) + (r₂ + 1) := by
      have hd := Nat.div_add_mod (m₂ - 1) (modProd S)
      omega
    have hm₁_mod : m₁ % modProd S = (r₁ + 1) % modProd S := by
      rw [hm₁_eq, Nat.mul_add_mod]
    have hm₂_mod : m₂ % modProd S = (r₂ + 1) % modProd S := by
      rw [hm₂_eq, Nat.mul_add_mod]
    have hmod_eq : (r₁ + 1) % modProd S = (r₂ + 1) % modProd S := by
      rw [← hm₁_mod, ← hm₂_mod, hr]
    have hr_eq : r₁ = r₂ := by
      rcases lt_or_eq_of_le (Nat.add_one_le_iff.mpr hr₁_lt) with hlt1 | heq1 <;>
        rcases lt_or_eq_of_le (Nat.add_one_le_iff.mpr hr₂_lt) with hlt2 | heq2
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod_eq
        omega
      · rw [Nat.mod_eq_of_lt hlt1, heq2, Nat.mod_self] at hmod_eq
        omega
      · rw [heq1, Nat.mod_self, Nat.mod_eq_of_lt hlt2] at hmod_eq
        omega
      · omega
    rw [hm₁_eq, hm₂_eq, hq, hr_eq]

/-! ### Part 4: Disproof of `a(k) / k → 2` -/

private lemma isTerm_not_zero : ¬ OMA.S_oeis_a274397.isTerm 0 := by
  rintro ⟨h0, _⟩
  omega

private lemma disproof_main : ¬ (type_of% @OMA.S_oeis_a274397.main) := by
  intro htend
  obtain ⟨S, hS_prop, hS_prod⟩ := exists_finset_primes_mod_five_four_prod_lt
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (hS_prop p hp).1
  let M : ℕ := modProd S
  let bad : ℕ := ((Finset.range M).filter (uncovered S)).card
  have hM_pos : 0 < M := modProd_pos hS_prime
  have hbad_eq : bad = ∏ p ∈ S, (p ^ 2 - (p - 1)) := uncovered_count_eq hS_prime
  have hratio_prod : (bad : ℝ) / (M : ℝ) = ∏ p ∈ S, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
    rw [hbad_eq]
    dsimp only [M, modProd]
    push_cast
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime := hS_prime p hp
    have hp1 : 1 ≤ p := hp_prime.one_lt.le
    have hple : p - 1 ≤ p ^ 2 := by
      rw [sq]
      exact (Nat.sub_le p 1).trans (Nat.le_mul_self p)
    have hcast1 : ((p ^ 2 - (p - 1) : ℕ) : ℝ) = (p : ℝ) ^ 2 - ((p : ℝ) - 1) := by
      rw [Nat.cast_sub hple, Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    rw [hcast1]
    field_simp [hp0]
  have h3bad : 3 * bad < M := by
    have hlt : (bad : ℝ) / (M : ℝ) < 1 / 3 := hratio_prod.symm ▸ hS_prod
    have hM_R : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hR : 3 * (bad : ℝ) < (M : ℝ) := by
      rw [div_lt_div_iff₀ hM_R (by norm_num)] at hlt
      linarith
    exact_mod_cast hR
  let c : ℕ := M - bad
  have hc_pos : 0 < c := by omega
  have hMc : (M : ℝ) / (c : ℝ) < 3 / 2 := by
    have h2M : 2 * M < 3 * c := by omega
    have h2MR : 2 * (M : ℝ) < 3 * (c : ℝ) := by exact_mod_cast h2M
    have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
    rw [div_lt_div_iff₀ hcR (by norm_num)]
    linarith
  have hcount_block : ∀ k : ℕ, k * c ≤ Nat.count OMA.S_oeis_a274397.isTerm (k * M + 1) := by
    intro k
    rw [Nat.count_eq_card_filter_range]
    have hsub : (Finset.Icc 1 (k * M)).filter (fun m => ¬ uncovered S m) ⊆
        (Finset.range (k * M + 1)).filter OMA.S_oeis_a274397.isTerm := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hex : ∃ p ∈ S, p ∣ m ∧ ¬ p ^ 2 ∣ m := by
        by_contra! hall
        exact hm.2 fun p hp h => h.2 (hall p hp h.1)
      rcases hex with ⟨p, hpS, hpm, hp2m⟩
      exact isTerm_of_prime_mod_five_four_exact_dvd (hS_prop p hpS).1 (hS_prop p hpS).2 hpm hp2m
    have hpart := Finset.card_filter_add_card_filter_not
      (s := Finset.Icc 1 (k * M)) (p := uncovered S)
    rw [Nat.card_Icc, add_tsub_cancel_right] at hpart
    have hbad_le := block_uncovered_card_le hS_prime k
    change ((Finset.Icc 1 (k * M)).filter (uncovered S)).card ≤ k * bad at hbad_le
    have hgood_ge : k * c ≤ ((Finset.Icc 1 (k * M)).filter (fun m => ¬ uncovered S m)).card := by
      have : k * c + k * bad = k * M := by
        dsimp only [c]
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : bad ≤ M)]
      omega
    exact hgood_ge.trans (Finset.card_le_card hsub)
  have hinf : (Set.ofPred OMA.S_oeis_a274397.isTerm).Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro n
    have hcnt : n + 1 ≤ ((Finset.range ((n + 1) * M + 1)).filter OMA.S_oeis_a274397.isTerm).card := by
      simpa [Nat.count_eq_card_filter_range] using
        (le_trans (Nat.le_mul_of_pos_right (n + 1) hc_pos) (hcount_block (n + 1)))
    have hnot : ∃ m ∈ (Finset.range ((n + 1) * M + 1)).filter OMA.S_oeis_a274397.isTerm, n < m := by
      by_contra! hall
      have h0 : 0 ∉ (Finset.range ((n + 1) * M + 1)).filter OMA.S_oeis_a274397.isTerm := by
        intro h0m
        exact isTerm_not_zero (Finset.mem_filter.mp h0m).2
      have hsub' : (Finset.range ((n + 1) * M + 1)).filter OMA.S_oeis_a274397.isTerm ⊆
          Finset.Icc 1 n := by
        intro m hm
        rw [Finset.mem_Icc]
        have hm0 : m ≠ 0 := fun h0e => h0 (h0e ▸ hm)
        exact ⟨Nat.pos_of_ne_zero hm0, hall m hm⟩
      have hcard' := (Finset.card_le_card hsub').trans_eq (Nat.card_Icc 1 n)
      omega
    rcases hnot with ⟨m, hm, hmn⟩
    exact ⟨m, (Finset.mem_filter.mp hm).2, hmn⟩
  have ha_le : ∀ k : ℕ, 1 ≤ k → OMA.S_oeis_a274397.a (k * c) ≤ k * M := by
    intro k hk
    have hkc_pos : 1 ≤ k * c := Nat.mul_pos hk hc_pos
    have hlt_cnt : k * c - 1 < Nat.count OMA.S_oeis_a274397.isTerm (k * M + 1) :=
      Nat.lt_of_lt_of_le (Nat.pred_lt (Nat.ne_of_gt hkc_pos)) (hcount_block k)
    have hnth : Nat.nth OMA.S_oeis_a274397.isTerm (k * c - 1) < k * M + 1 :=
      (Nat.lt_nth_iff_count_lt hinf).mp hlt_cnt
    exact Nat.lt_succ_iff.mp hnth
  have hsubseq : Filter.Tendsto (fun k : ℕ => k * c) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => le_trans hk (Nat.le_mul_of_pos_right k hc_pos)⟩
  have htend_sub : Filter.Tendsto
      (fun k : ℕ => (OMA.S_oeis_a274397.a (k * c) : ℝ) / ((k * c : ℕ) : ℝ))
      Filter.atTop (nhds (2 : ℝ)) :=
    htend.comp hsubseq
  have hle_ev : ∀ᶠ k in Filter.atTop,
      (OMA.S_oeis_a274397.a (k * c) : ℝ) / ((k * c : ℕ) : ℝ) ≤ (M : ℝ) / (c : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_R : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hc_R : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
    calc
      (OMA.S_oeis_a274397.a (k * c) : ℝ) / ((k * c : ℕ) : ℝ)
          ≤ ((k * M : ℕ) : ℝ) / ((k * c : ℕ) : ℝ) := by
            gcongr
            exact ha_le k hk
      _ = (M : ℝ) / (c : ℝ) := by
            push_cast
            field_simp [ne_of_gt hk_R, ne_of_gt hc_R]
  have h2_le : (2 : ℝ) ≤ (M : ℝ) / (c : ℝ) :=
    le_of_tendsto htend_sub hle_ev
  linarith

end OMA.A274397

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a274397.main) := OMA.A274397.disproof_main
