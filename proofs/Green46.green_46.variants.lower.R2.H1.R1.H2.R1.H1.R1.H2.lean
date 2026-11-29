import OMAReductions.R_Green46_green_46_variants_lower_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Step H2 of reduction Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1

Elementary prime counting, no prime number theorem.

* Erdős's proof of Bertrand's postulate, keeping the primes of `(n, 2n]`, gives
  `C(2n, n) ≤ (2n)^√(2n) · 4^(2n/3) · ∏_{n<p≤2n} p`; with `4^n < n · C(2n, n)` this yields
  `#{n < p ≤ 2n} · log (2n) ≥ (n/3) log 4 - log n - √(2n) log (2n)` (`card_primes_Ioc_ge`).
* At `n = r²` this gives at least `r` primes in `(r², 2r²] ⊆ (r, 2r²]` once `r ≥ 900`; any `r`
  of them form the required tuple `H` (here `r = ⌊(log x)^(1/5)⌋ → ∞`).
* At `n = ⌊x/2⌋` it gives `#{x/2 < p ≤ x} ≥ x / (10 log x)` for `x ≥ 32⁴`.
* The upper bound `#{x/2 < p ≤ x} ≤ π(x) ≤ 2 log 4 · x / log x + √x ≤ 4 x / log x` is
  Mathlib's `Chebyshev.pi_le_log4_mul_div`.
-/

open Finset Real Filter

namespace P36H2

/-- Central binomial coefficient bound with the primes of `(n, 2n]` kept (Erdős's proof of
Bertrand's postulate, as in Mathlib's `centralBinom_le_of_no_bertrand_prime`). -/
theorem centralBinom_le (n : ℕ) (n_large : 2 < n) :
    Nat.centralBinom n ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
      ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
  let f : ℕ → ℕ := fun x => x ^ (Nat.centralBinom n).factorization x
  have h1 : (∏ p ∈ Finset.range (2 * n / 3 + 1), f p) *
      (∏ p ∈ Finset.Ico (2 * n / 3 + 1) (n + 1), f p) *
      (∏ p ∈ Finset.Ico (n + 1) (2 * n + 1), f p) = Nat.centralBinom n := by
    rw [Finset.range_eq_Ico, Finset.prod_Ico_consecutive _ (by omega) (by omega),
      Finset.prod_Ico_consecutive _ (by omega) (by omega), ← Finset.range_eq_Ico]
    exact Nat.prod_pow_factorization_centralBinom n
  have h2 : ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (n + 1), f p = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    rw [Finset.mem_Ico] at hp
    by_cases hpp : p.Prime
    · show p ^ (Nat.centralBinom n).factorization p = 1
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul n_large (by omega)
        (by omega), pow_zero]
    · show p ^ (Nat.centralBinom n).factorization p = 1
      rw [Nat.factorization_eq_zero_of_not_prime _ hpp, pow_zero]
  have h3 : ∏ p ∈ Finset.Ico (n + 1) (2 * n + 1), f p ≤
      ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
    have hset : Finset.Ico (n + 1) (2 * n + 1) = Finset.Ioc n (2 * n) := by
      ext p
      simp only [Finset.mem_Ico, Finset.mem_Ioc]
      omega
    rw [hset, ← Finset.prod_filter_mul_prod_filter_not (Finset.Ioc n (2 * n)) Nat.Prime]
    have hnp : ∏ p ∈ (Finset.Ioc n (2 * n)).filter (fun p => ¬ p.Prime), f p = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      simp only [Finset.mem_filter] at hp
      show p ^ (Nat.centralBinom n).factorization p = 1
      rw [Nat.factorization_eq_zero_of_not_prime _ hp.2, pow_zero]
    rw [hnp, mul_one]
    apply Finset.prod_le_prod'
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    show p ^ (Nat.centralBinom n).factorization p ≤ p
    have hle : (Nat.centralBinom n).factorization p ≤ 1 := by
      unfold Nat.centralBinom
      apply Nat.factorization_choose_le_one
      have : n + 1 ≤ p := hp.1.1
      nlinarith
    calc p ^ (Nat.centralBinom n).factorization p ≤ p ^ 1 :=
          Nat.pow_le_pow_right hp.2.pos hle
      _ = p := pow_one p
  have h0 : ∏ p ∈ Finset.range (2 * n / 3 + 1), f p ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    have n_pos : 0 < n := by omega
    have n2_pos : 1 ≤ 2 * n := by omega
    let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
    have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h
      dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
    rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact Nat.pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  calc Nat.centralBinom n = (∏ p ∈ Finset.range (2 * n / 3 + 1), f p) *
      (∏ p ∈ Finset.Ico (2 * n / 3 + 1) (n + 1), f p) *
      (∏ p ∈ Finset.Ico (n + 1) (2 * n + 1), f p) := h1.symm
    _ ≤ ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) * 1 *
        ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
      rw [h2]
      exact Nat.mul_le_mul (Nat.mul_le_mul h0 le_rfl) h3
    _ = (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
        ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by ring

/-- Logarithmic form: Chebyshev-type lower bound for the primes in `(n, 2n]`. -/
theorem card_primes_Ioc_ge (n : ℕ) (hn : 4 ≤ n) :
    (n : ℝ) / 3 * Real.log 4 - Real.log n - √(2 * n) * Real.log (2 * n) ≤
      (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) * Real.log (2 * n) := by
  set B := (Finset.Ioc n (2 * n)).filter Nat.Prime with hB
  set Q : ℕ := ∏ p ∈ B, p with hQ
  have hQpos : 0 < Q := Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.pos
  have key : 4 ^ n < n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * Q) :=
    lt_of_lt_of_le (Nat.four_pow_lt_mul_centralBinom n hn)
      (Nat.mul_le_mul_left n (centralBinom_le n (by omega)))
  have keyR : (4 : ℝ) ^ n < (n : ℝ) * (((2 * n : ℕ) : ℝ) ^ Nat.sqrt (2 * n) *
      (4 : ℝ) ^ (2 * n / 3) * (Q : ℝ)) := by
    exact_mod_cast key
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2n0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * n by omega)
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hlog := Real.log_lt_log (by positivity) keyR
  rw [Real.log_pow, Real.log_mul hn0.ne' (by positivity), Real.log_mul (by positivity) hQ0.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  -- log Q ≤ card B * log (2n)
  have hlogQ : Real.log (Q : ℝ) ≤ (B.card : ℝ) * Real.log (2 * n) := by
    rw [hQ, Nat.cast_prod, Real.log_prod (fun p hp => by
      have := (Finset.mem_filter.1 hp).2.pos
      positivity)]
    have : ∀ p ∈ B, Real.log (p : ℝ) ≤ Real.log (2 * n) := by
      intro p hp
      have hp' := Finset.mem_filter.1 hp
      have hp1 : (0 : ℝ) < p := by exact_mod_cast hp'.2.pos
      have hp2 : (p : ℝ) ≤ 2 * n := by
        have := (Finset.mem_Ioc.1 hp'.1).2
        exact_mod_cast this
      exact Real.log_le_log hp1 hp2
    calc ∑ p ∈ B, Real.log (p : ℝ) ≤ ∑ _p ∈ B, Real.log (2 * n) := Finset.sum_le_sum this
      _ = (B.card : ℝ) * Real.log (2 * n) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsqrt : (Nat.sqrt (2 * n) : ℝ) ≤ √(2 * n) := by
    have := Real.nat_sqrt_le_real_sqrt (a := 2 * n)
    push_cast at this
    exact this
  have hdiv : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * n / 3 := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 3)
    push_cast at this
    exact this
  have hl2n : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have e2n : (((2 * n : ℕ) : ℝ)) = 2 * (n : ℝ) := by push_cast; ring
  rw [e2n] at hlog
  have t1 : (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * n) ≤ √(2 * n) * Real.log (2 * n) :=
    mul_le_mul_of_nonneg_right hsqrt hl2n
  have t2 : ((2 * n / 3 : ℕ) : ℝ) * Real.log 4 ≤ 2 * n / 3 * Real.log 4 :=
    mul_le_mul_of_nonneg_right hdiv hl4
  nlinarith

lemma log_le_four_rpow (y : ℝ) (hy : 0 < y) : Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
  have hv : 0 < y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hy _
  have h4 : (y ^ (1 / 4 : ℝ)) ^ 4 = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    norm_num
  have := Real.log_le_sub_one_of_pos hv
  have e : Real.log y = 4 * Real.log (y ^ (1 / 4 : ℝ)) := by
    conv_lhs => rw [← h4]
    rw [Real.log_pow]
    norm_num
  rw [e]
  linarith

/-- Pure real inequality behind the lower bound on `π(x) - π(x/2)`. -/
lemma lower_real {v n x : ℝ} (hv : 32 ≤ v) (hx : x = v ^ 4) (hn1 : (x - 1) / 2 ≤ n)
    (_hn2 : 2 * n ≤ x) (hl4 : 1.386 ≤ Real.log 4) (hlogx : Real.log x ≤ 4 * v)
    (hlogn : Real.log n ≤ Real.log x) (hlog2n : Real.log (2 * n) ≤ Real.log x)
    (hsq : √(2 * n) ≤ v ^ 2) (hl2n : 0 ≤ Real.log (2 * n)) :
    x / 10 ≤ n / 3 * Real.log 4 - Real.log n - √(2 * n) * Real.log (2 * n) := by
  have hv0 : 0 < v := by linarith
  have a1 : √(2 * n) * Real.log (2 * n) ≤ 4 * v ^ 3 := by
    have hs0 : 0 ≤ √(2 * n) := Real.sqrt_nonneg _
    calc √(2 * n) * Real.log (2 * n) ≤ v ^ 2 * Real.log (2 * n) :=
          mul_le_mul_of_nonneg_right hsq hl2n
      _ ≤ v ^ 2 * (4 * v) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = 4 * v ^ 3 := by ring
  have hx1 : 1 ≤ x := by
    rw [hx]
    have : (1 : ℝ) ≤ v := by linarith
    exact one_le_pow₀ this
  have hn0 : 0 ≤ n := by linarith
  have a2 : n / 3 * 1.386 ≤ n / 3 * Real.log 4 := by
    apply mul_le_mul_of_nonneg_left hl4
    linarith
  have a3 : (0.131 : ℝ) * v ^ 4 ≥ 4 * v ^ 3 + 4 * v + 1 := by
    have h1 : 4 * v ^ 3 + 4 * v + 1 ≤ 4.1 * v ^ 3 := by nlinarith
    have h2 : 4.1 * v ^ 3 ≤ 0.131 * v ^ 4 := by
      have : 0.131 * v ^ 4 - 4.1 * v ^ 3 = v ^ 3 * (0.131 * v - 4.1) := by ring
      have : 0 ≤ v ^ 3 * (0.131 * v - 4.1) := by
        apply mul_nonneg (by positivity)
        linarith
      linarith
    linarith
  linarith

/-- Pure real inequality behind the upper bound on `π(x) - π(x/2)`. -/
lemma upper_real {v x c L : ℝ} (hv : 32 ≤ v) (hx : x = v ^ 4) (hL : 0 < L)
    (hlogx : L ≤ 4 * v) (hl4 : Real.log 4 < 1.3863)
    (hc : c ≤ Real.log 4 * x / (L / 2) + v ^ 2) :
    c ≤ 4 * x / L := by
  have hv0 : 0 < v := by linarith
  have e1 : Real.log 4 * x / (L / 2) = 2 * Real.log 4 * x / L := by
    field_simp
  rw [e1] at hc
  have key : v ^ 2 ≤ (4 - 2 * Real.log 4) * x / L := by
    rw [le_div_iff₀ hL, hx]
    have h1 : v ^ 2 * L ≤ v ^ 2 * (4 * v) := mul_le_mul_of_nonneg_left hlogx (by positivity)
    have h2 : v ^ 2 * (4 * v) ≤ (4 - 2 * Real.log 4) * v ^ 4 := by
      have : 1.2274 ≤ 4 - 2 * Real.log 4 := by linarith
      have h3 : v ^ 2 * (4 * v) ≤ 1.2274 * v ^ 4 := by
        have : 1.2274 * v ^ 4 - v ^ 2 * (4 * v) = v ^ 3 * (1.2274 * v - 4) := by ring
        have : 0 ≤ v ^ 3 * (1.2274 * v - 4) := by
          apply mul_nonneg (by positivity)
          linarith
        linarith
      have h4 : 1.2274 * v ^ 4 ≤ (4 - 2 * Real.log 4) * v ^ 4 :=
        mul_le_mul_of_nonneg_right this (by positivity)
      linarith
    linarith
  have e2 : 4 * x / L = 2 * Real.log 4 * x / L + (4 - 2 * Real.log 4) * x / L := by
    field_simp
    ring
  rw [e2]
  linarith

/-- Pure real inequality for the admissible tuple: `r ≤ #primes in (r², 2r²]`. -/
lemma tuple_real {u r c : ℝ} (hu : 30 ≤ u) (hr : r = u ^ 2) (hl4 : 1.386 ≤ Real.log 4)
    (hlogr : Real.log r ≤ 2 * u) (hlog2 : Real.log (2 * r ^ 2) ≤ 4 * u + 1)
    (hlog2' : 0 < Real.log (2 * r ^ 2))
    (hsq : √(2 * r ^ 2) ≤ 1.415 * r)
    (hc : r ^ 2 / 3 * Real.log 4 - Real.log (r ^ 2) - √(2 * r ^ 2) * Real.log (2 * r ^ 2) ≤
      c * Real.log (2 * r ^ 2)) :
    r ≤ c := by
  have hu0 : 0 < u := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hlogr2 : Real.log (r ^ 2) = 2 * Real.log r := by rw [Real.log_pow]; norm_num
  rw [hlogr2] at hc
  by_contra hcr
  push Not at hcr
  have h1 : c * Real.log (2 * r ^ 2) < r * Real.log (2 * r ^ 2) :=
    mul_lt_mul_of_pos_right hcr hlog2'
  -- r^2/3 * log 4 - 2 log r - sqrt(2 r^2) log(2 r^2) < r log(2 r^2)
  have h2 : √(2 * r ^ 2) * Real.log (2 * r ^ 2) ≤ 1.415 * r * (4 * u + 1) := by
    have : 0 ≤ √(2 * r ^ 2) := Real.sqrt_nonneg _
    calc √(2 * r ^ 2) * Real.log (2 * r ^ 2) ≤ (1.415 * r) * Real.log (2 * r ^ 2) :=
          mul_le_mul_of_nonneg_right hsq hlog2'.le
      _ ≤ 1.415 * r * (4 * u + 1) := mul_le_mul_of_nonneg_left hlog2 (by positivity)
  have h3 : r * Real.log (2 * r ^ 2) ≤ r * (4 * u + 1) := mul_le_mul_of_nonneg_left hlog2 hr0.le
  have h4 : r ^ 2 / 3 * 1.386 ≤ r ^ 2 / 3 * Real.log 4 :=
    mul_le_mul_of_nonneg_left hl4 (by positivity)
  rw [hr] at h2 h3 h4 hlogr
  have h5 : (2.415 : ℝ) * u ^ 2 * (4 * u + 1) + 4 * u < u ^ 4 * 0.462 := by
    have : (2.415 : ℝ) * u ^ 2 * (4 * u + 1) + 4 * u ≤ 10 * u ^ 3 := by nlinarith
    have : 10 * u ^ 3 < u ^ 4 * 0.462 := by
      have e : u ^ 4 * 0.462 - 10 * u ^ 3 = u ^ 3 * (0.462 * u - 10) := by ring
      have : 0 < u ^ 3 * (0.462 * u - 10) := by
        apply mul_pos (by positivity)
        linarith
      linarith
    linarith
  rw [hr] at h1 hc
  nlinarith

lemma log4_gt : (1.386 : ℝ) ≤ Real.log 4 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_two_gt_d9
  rw [h]
  linarith

lemma log4_lt : Real.log 4 < (1.3863 : ℝ) := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_two_lt_d9
  rw [h]
  linarith

theorem main : OMA.R_Green46_green_46_variants_lower_R2_H1_R1_H2_R1_H1_R1.H2 := by
  have hr_tend : Tendsto (fun x : ℕ => ⌊(Real.log (x : ℝ)) ^ (1 / 5 : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [hr_tend.eventually_ge_atTop 900, Filter.eventually_ge_atTop (32 ^ 4 : ℕ)]
    with x hr hx
  intro X r P
  have hrr : 900 ≤ r := hr
  have hxR : ((32 : ℝ) ^ 4) ≤ (x : ℝ) := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hX : X = (x : ℝ) := rfl
  set v : ℝ := (x : ℝ) ^ (1 / 4 : ℝ) with hv_def
  have hv4 : (x : ℝ) = v ^ 4 := by
    rw [hv_def, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hv0 : 0 < v := Real.rpow_pos_of_pos hx0 _
  have hv32 : 32 ≤ v := by
    by_contra h
    push Not at h
    have : v ^ 4 < 32 ^ 4 := by gcongr
    linarith
  have hsqx : √(x : ℝ) = v ^ 2 := by
    rw [hv4, show v ^ 4 = (v ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hlogx4 : Real.log (x : ℝ) ≤ 4 * v := log_le_four_rpow _ hx0
  have hlogx0 : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · -- admissible tuple: r primes in (r^2, 2 r^2]
    have hm4 : 4 ≤ r ^ 2 := by nlinarith
    have hc := card_primes_Ioc_ge (r ^ 2) hm4
    set B := (Finset.Ioc (r ^ 2) (2 * r ^ 2)).filter Nat.Prime with hB
    have hrR : (900 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrr
    have hr0 : (0 : ℝ) < r := by linarith
    set u : ℝ := √(r : ℝ) with hu_def
    have hur : (r : ℝ) = u ^ 2 := by rw [hu_def, Real.sq_sqrt hr0.le]
    have hu30 : 30 ≤ u := by
      rw [hu_def]
      rw [Real.le_sqrt (by norm_num) hr0.le]
      linarith
    have hlogr : Real.log (r : ℝ) ≤ 2 * u := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < u by linarith)
      have h2 : Real.log (r : ℝ) = 2 * Real.log u := by
        rw [hur, Real.log_pow]
        norm_num
      linarith
    have hlog2 : Real.log (2 * (r : ℝ) ^ 2) ≤ 4 * u + 1 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    have hlog2' : 0 < Real.log (2 * (r : ℝ) ^ 2) := Real.log_pos (by nlinarith)
    have hsq : √(2 * (r : ℝ) ^ 2) ≤ 1.415 * r := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · nlinarith
    have hc' : (r : ℝ) ^ 2 / 3 * Real.log 4 - Real.log ((r : ℝ) ^ 2) -
        √(2 * (r : ℝ) ^ 2) * Real.log (2 * (r : ℝ) ^ 2) ≤ (B.card : ℝ) * Real.log (2 * (r : ℝ) ^ 2) := by
      have := hc
      push_cast at this
      exact this
    have hcard : (r : ℝ) ≤ (B.card : ℝ) :=
      tuple_real hu30 hur log4_gt hlogr hlog2 hlog2' hsq hc'
    have hcardN : r ≤ B.card := by exact_mod_cast hcard
    obtain ⟨H, hHB, hHc⟩ := Finset.exists_subset_card_eq hcardN
    refine ⟨H, hHc, fun h hh => ?_⟩
    have hb := Finset.mem_filter.1 (hHB hh)
    have hb2 := Finset.mem_Ioc.1 hb.1
    refine ⟨hb.2, ?_, hb2.2⟩
    have : r < r ^ 2 := by nlinarith
    omega
  · -- lower bound for primes in (x/2, x]
    set n := x / 2 with hn_def
    have hn4 : 4 ≤ n := by omega
    have hc := card_primes_Ioc_ge n hn4
    have hsub : (Finset.Ioc n (2 * n)).filter Nat.Prime ⊆ P := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      show p ∈ (Finset.Ioc (x / 2) x).filter Nat.Prime
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
    have hcardle : (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1 : ((x : ℝ) - 1) / 2 ≤ n := by
      have : x ≤ 2 * n + 1 := by omega
      have : (x : ℝ) ≤ 2 * n + 1 := by exact_mod_cast this
      linarith
    have hn2 : 2 * (n : ℝ) ≤ x := by
      have : 2 * n ≤ x := by omega
      exact_mod_cast this
    have hlogn : Real.log n ≤ Real.log x := Real.log_le_log hn0 (by linarith)
    have hlog2n : Real.log (2 * n) ≤ Real.log x := Real.log_le_log (by positivity) hn2
    have hl2n : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      linarith)
    have hsq : √(2 * (n : ℝ)) ≤ v ^ 2 := by
      rw [← hsqx]
      exact Real.sqrt_le_sqrt hn2
    have hlow := lower_real hv32 hv4 hn1 hn2 log4_gt hlogx4 hlogn hlog2n hsq hl2n
    have hcard_log : (x : ℝ) / 10 ≤
        (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) * Real.log x := by
      have hc0 : (0 : ℝ) ≤ (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hlog2n hc0
      linarith
    rw [hX, mul_div_assoc, show (1 / 10 : ℝ) * ((x : ℝ) / Real.log x) = (x : ℝ) / 10 / Real.log x by ring,
      div_le_iff₀ hlogx0]
    have := mul_le_mul_of_nonneg_right hcardle hlogx0.le
    linarith
  · -- upper bound
    have hsub : P ⊆ Nat.primesLE x := by
      intro p hp
      have hp' : p ∈ (Finset.Ioc (x / 2) x).filter Nat.Prime := hp
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp'
      exact Nat.mem_primesLE.mpr ⟨hp'.1.2, hp'.2⟩
    have hcard : (P.card : ℝ) ≤ (Nat.primeCounting x : ℝ) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast Finset.card_le_card hsub
    have hpi := Chebyshev.pi_le_log4_mul_div (x := (x : ℝ)) (by linarith)
    rw [Nat.floor_natCast, Real.log_sqrt hx0.le, hsqx] at hpi
    rw [hX]
    exact upper_real hv32 hv4 hlogx0 hlogx4 log4_lt (hcard.trans hpi)

end P36H2

theorem OMA.solution : OMA.R_Green46_green_46_variants_lower_R2_H1_R1_H2_R1_H1_R1.H2 :=
  P36H2.main
