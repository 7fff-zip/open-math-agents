import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2_H2_R1

/-!
# Proof of Danicic's higher-degree polynomial recurrence (weak form)

We prove `OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2_H2_R1.H2`:
for every integer `D ≥ 3`, every real `α`, and every integer `Q ≥ 1`, there exist
`1 ≤ r ≤ Q^(2^(2^(D+2)))` and `n : ℤ` such that `|α * r^D - n| ≤ Q⁻¹`.

The proof is completely elementary and self-contained:
1. For `Q = 1`, take `r = 1` and `n = round α`.
2. For `Q ≥ 2`, set `k = 2 * D^2`, `S = Q^(4 * 2^k)`, `R = S^k = Q^(8 * D^2 * 2^(2*D^2))`,
   `U = R^(D - 1)`, `X = 2 * D! * Q^2 * U`, and `Y = Q^(8 * D^2 * 2^(2*D^2) - 1)`.
   By Dirichlet's approximation theorem, pick reduced `a / q` with `1 ≤ q ≤ X` and
   `|q * α - a| ≤ X⁻¹`.
3. If `q ≤ Y`, taking `r = q` and `n = a * q^(D - 1)` gives `|α * q^D - n| ≤ Q⁻¹`.
4. Otherwise `Y < q ≤ X`. Assuming for contradiction that `|α * r^D - round (α * r^D)| > Q⁻¹`
   for all `1 ≤ r ≤ R`, the Fejér kernel of order `M = Q^2` yields some `1 ≤ k₀ < M` with
   `‖∑_{r=1}^R e(k₀ α r^D)‖ ≥ 3 R / (8 Q^2)`.
5. Iterating Weyl differencing `D - 1` times turns `k₀ α r^D` into linear phases
   `D! * k₀ * (h₁ ⋯ h_{D-1}) * α * r`. Grouping by `u = h₁ ⋯ h_{D-1} ≤ R^(D - 1)` using the
   elementary divisor bound `τ(u)^k ≤ (k^(2^k))^k * u` and bounding the resulting geometric sum
   over `u` via residue classes modulo `q_m = q / gcd(D! * k₀, q)` with `∑_{v=1}^{q_m-1} 1/v ≤ 1 + log q_m`
   contradicts the lower bound for every `D ≥ 3` and `Q ≥ 2`.
-/

namespace DanicicProof

open Finset Complex Real
open scoped BigOperators

/- ### Section 1: Basic complex exponential and Fejér kernel -/

private noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

private lemma e_zero : e 0 = 1 := by
  simp [e]

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma e_nat_mul (m : ℕ) (x : ℝ) : e ((m : ℝ) * x) = (e x) ^ m := by
  induction m with
  | zero => simp [e_zero]
  | succ m ih =>
    push_cast
    rw [add_mul, one_mul, e_add, pow_succ, ih]

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma e_int (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) =
      (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma e_add_int (x : ℝ) (n : ℤ) : e (x + n) = e x := by
  rw [e_add, e_int, mul_one]

private lemma conj_e (x : ℝ) : starRingEnd ℂ (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma re_e_neg (x : ℝ) : (e (-x)).re = (e x).re := by
  rw [← conj_e, Complex.conj_re]

private lemma norm_sq_add_complex (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z * starRingEnd ℂ w).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma four_mul_abs_sub_round_le_norm_e_sub_one (x : ℝ) :
    4 * |x - round x| ≤ ‖e x - 1‖ := by
  set t : ℝ := x - round x with ht_def
  have hxt : x = t + round x := by linarith
  have he : e x = e t := by rw [hxt, e_add_int]
  rw [he]
  have hfactor : e t - 1 =
      Complex.exp ((Real.pi * t : ℝ) * Complex.I) *
        (2 * Complex.I * ((Real.sin (Real.pi * t) : ℝ) : ℂ)) := by
    have hsin : 2 * Complex.I * ((Real.sin (Real.pi * t) : ℝ) : ℂ) =
        Complex.exp ((Real.pi * t : ℝ) * Complex.I) -
          Complex.exp (-((Real.pi * t : ℝ) * Complex.I)) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : Complex.exp (-((Real.pi * t : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-((Real.pi * t : ℝ) * Complex.I)) := by congr 1; ring
      rw [h1]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    rw [add_neg_cancel, Complex.exp_zero]
    unfold e
    congr 2
    push_cast
    ring
  rw [hfactor, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have ht_le : |t| ≤ 1 / 2 := abs_sub_round x
  have hpi_nonneg : 0 ≤ Real.pi * |t| := by positivity
  have hpi_le : Real.pi * |t| ≤ Real.pi / 2 := by
    have := mul_le_mul_of_nonneg_left ht_le Real.pi_pos.le
    linarith
  have hsin_abs : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at hpi_le ⊢
      exact abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))
    · rw [abs_of_neg ht0] at hpi_le ⊢
      have h1 : Real.pi * t = -(Real.pi * (-t)) := by ring
      rw [h1, Real.sin_neg, abs_neg]
      exact abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  rw [hsin_abs]
  have hsin_ge := Real.mul_le_sin hpi_nonneg hpi_le
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsimp : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by
    field_simp
  linarith

private lemma norm_geom_sum_range_e_le (N : ℕ) {x : ℝ} (hx : 0 < |x - round x|) :
    ‖∑ m ∈ Finset.range N, e ((m : ℝ) * x)‖ ≤ (2 * |x - round x|)⁻¹ := by
  have hrew : ∑ m ∈ Finset.range N, e ((m : ℝ) * x) = ∑ m ∈ Finset.range N, (e x) ^ m := by
    refine Finset.sum_congr rfl fun m _ => e_nat_mul m x
  rw [hrew]
  have hmul : (∑ m ∈ Finset.range N, (e x) ^ m) * (e x - 1) = (e x) ^ N - 1 :=
    geom_sum_mul (e x) N
  have hnorm_mul : ‖∑ m ∈ Finset.range N, (e x) ^ m‖ * ‖e x - 1‖ ≤ 2 := by
    rw [← norm_mul, hmul]
    calc ‖(e x) ^ N - 1‖ ≤ ‖(e x) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖e x‖ ^ N + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [norm_e, one_pow]; norm_num
  have hlb : 4 * |x - round x| ≤ ‖e x - 1‖ := four_mul_abs_sub_round_le_norm_e_sub_one x
  have hpos : 0 < 2 * |x - round x| := by positivity
  have h1 : ‖∑ m ∈ Finset.range N, (e x) ^ m‖ * (4 * |x - round x|) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hlb (norm_nonneg _)).trans hnorm_mul
  rw [← one_div, le_div_iff₀ hpos]
  linarith

private lemma sum_Icc_one_e_eq (N : ℕ) (x : ℝ) :
    ∑ r ∈ Finset.Icc 1 N, e ((r : ℝ) * x) = e x * ∑ m ∈ Finset.range N, e ((m : ℝ) * x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), Finset.sum_range_succ, mul_add, ← ih, add_comm]
    congr 1
    rw [← e_add]
    congr 1
    push_cast
    ring

private lemma norm_sum_Icc_one_e_le (N : ℕ) {x : ℝ} (hx : 0 < |x - round x|) :
    ‖∑ r ∈ Finset.Icc 1 N, e ((r : ℝ) * x)‖ ≤ (2 * |x - round x|)⁻¹ := by
  rw [sum_Icc_one_e_eq, norm_mul, norm_e, one_mul]
  exact norm_geom_sum_range_e_le N hx

private lemma norm_sum_Icc_one_e_le_card (N : ℕ) (x : ℝ) :
    ‖∑ r ∈ Finset.Icc 1 N, e ((r : ℝ) * x)‖ ≤ (N : ℝ) := by
  calc ‖∑ r ∈ Finset.Icc 1 N, e ((r : ℝ) * x)‖
      ≤ ∑ r ∈ Finset.Icc 1 N, ‖e ((r : ℝ) * x)‖ := norm_sum_le _ _
    _ = ∑ _r ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_e _
    _ = (N : ℝ) := by simp

private lemma fejer_sq_norm (M : ℕ) (x : ℝ) :
    ‖∑ m ∈ Finset.range M, e ((m : ℝ) * x)‖ ^ 2 =
      (M : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 M, ((M - k : ℕ) : ℝ) * (e ((k : ℝ) * x)).re := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, norm_sq_add_complex, ih, norm_e, one_pow]
    have hcross : ((∑ m ∈ Finset.range M, e ((m : ℝ) * x)) * starRingEnd ℂ (e ((M : ℝ) * x))).re =
        ∑ k ∈ Finset.Ico 1 (M + 1), (e ((k : ℝ) * x)).re := by
      rw [conj_e, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_nbij (fun m => M - m) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_range] at hm
        simp only [Finset.mem_Ico]
        omega
      · intro m₁ hm₁ m₂ hm₂ h
        simp only [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
        dsimp only at h
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        refine ⟨M - k, by simp only [Finset.mem_coe, Finset.mem_range]; omega, ?_⟩
        dsimp only
        omega
      · intro m hm
        simp only [Finset.mem_range] at hm
        rw [← e_add]
        have harg : (m : ℝ) * x + -((M : ℝ) * x) = -(((M - m : ℕ) : ℝ) * x) := by
          rw [Nat.cast_sub hm.le]
          ring
        rw [harg, re_e_neg]
    rw [hcross]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · have hIco : Finset.Ico 1 (M + 1) = insert M (Finset.Ico 1 M) := by
        ext a; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hterm : ((M + 1 - M : ℕ) : ℝ) = 1 := by
        rw [show M + 1 - M = 1 by omega]; simp
      rw [hterm, one_mul]
      have hsum : ∑ k ∈ Finset.Ico 1 M, ((M + 1 - k : ℕ) : ℝ) * (e ((k : ℝ) * x)).re =
          ∑ k ∈ Finset.Ico 1 M, ((M - k : ℕ) : ℝ) * (e ((k : ℝ) * x)).re +
          ∑ k ∈ Finset.Ico 1 M, (e ((k : ℝ) * x)).re := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_Ico] at hk
        have hsub : M + 1 - k = (M - k) + 1 := by omega
        rw [hsub]
        push_cast
        ring
      rw [hsum]
      push_cast
      ring

private lemma exists_large_exp_sum (D Q R : ℕ) (α : ℝ) (hQ : 2 ≤ Q) (hR : 1 ≤ R)
    (hdist : ∀ r ∈ Finset.Icc 1 R, (Q : ℝ)⁻¹ < |α * (r : ℝ) ^ D - round (α * (r : ℝ) ^ D)|) :
    ∃ k ∈ Finset.Ico 1 (Q ^ 2),
      3 * (R : ℝ) / (8 * (Q : ℝ) ^ 2) ≤ ‖∑ r ∈ Finset.Icc 1 R, e ((k : ℝ) * α * (r : ℝ) ^ D)‖ := by
  set M : ℕ := Q ^ 2
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQpos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hMpos : 1 ≤ M := Nat.one_le_pow 2 Q (by omega)
  have hMR : (M : ℝ) = (Q : ℝ) ^ 2 := by simp only [M]; push_cast; rfl
  have hfejer_le : ∀ r ∈ Finset.Icc 1 R,
      ‖∑ m ∈ Finset.range M, e ((m : ℝ) * (α * (r : ℝ) ^ D))‖ ^ 2 / (M : ℝ) ≤ 1 / 4 := by
    intro r hr
    have hd := hdist r hr
    have hdpos : 0 < |α * (r : ℝ) ^ D - round (α * (r : ℝ) ^ D)| := lt_trans (by positivity) hd
    have hgeom := norm_geom_sum_range_e_le M hdpos
    have hbound : (2 * |α * (r : ℝ) ^ D - round (α * (r : ℝ) ^ D)|)⁻¹ ≤ (Q : ℝ) / 2 := by
      have h1 : 2 * (Q : ℝ)⁻¹ ≤ 2 * |α * (r : ℝ) ^ D - round (α * (r : ℝ) ^ D)| := by linarith
      have h2 := inv_anti₀ (by positivity : (0 : ℝ) < 2 * (Q : ℝ)⁻¹) h1
      have h3 : (2 * (Q : ℝ)⁻¹)⁻¹ = (Q : ℝ) / 2 := by field_simp
      linarith
    have hnorm := hgeom.trans hbound
    have hsq : ‖∑ m ∈ Finset.range M, e ((m : ℝ) * (α * (r : ℝ) ^ D))‖ ^ 2 ≤ ((Q : ℝ) / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ)), hMR]
    linarith
  have hsum_le :
      ∑ r ∈ Finset.Icc 1 R,
        (‖∑ m ∈ Finset.range M, e ((m : ℝ) * (α * (r : ℝ) ^ D))‖ ^ 2 / (M : ℝ)) ≤ (R : ℝ) / 4 := by
    calc ∑ r ∈ Finset.Icc 1 R,
          (‖∑ m ∈ Finset.range M, e ((m : ℝ) * (α * (r : ℝ) ^ D))‖ ^ 2 / (M : ℝ))
        ≤ ∑ _r ∈ Finset.Icc 1 R, ((1 : ℝ) / 4) := Finset.sum_le_sum hfejer_le
      _ = (R : ℝ) / 4 := by simp; ring
  have hsum_eq :
      ∑ r ∈ Finset.Icc 1 R,
        (‖∑ m ∈ Finset.range M, e ((m : ℝ) * (α * (r : ℝ) ^ D))‖ ^ 2 / (M : ℝ)) =
        (R : ℝ) + (2 / (M : ℝ)) * ∑ k ∈ Finset.Ico 1 M,
          ((M - k : ℕ) : ℝ) * (∑ r ∈ Finset.Icc 1 R, e ((k : ℝ) * α * (r : ℝ) ^ D)).re := by
    have hterm : ∀ r ∈ Finset.Icc 1 R,
        ‖∑ m ∈ Finset.range M, e ((m : ℝ) * (α * (r : ℝ) ^ D))‖ ^ 2 / (M : ℝ) =
          1 + (2 / (M : ℝ)) * ∑ k ∈ Finset.Ico 1 M,
            ((M - k : ℕ) : ℝ) * (e ((k : ℝ) * α * (r : ℝ) ^ D)).re := by
      intro r _
      rw [fejer_sq_norm]
      have hMne : (M : ℝ) ≠ 0 := by positivity
      have harg : ∑ k ∈ Finset.Ico 1 M, ((M - k : ℕ) : ℝ) * (e ((k : ℝ) * (α * (r : ℝ) ^ D))).re =
          ∑ k ∈ Finset.Ico 1 M, ((M - k : ℕ) : ℝ) * (e ((k : ℝ) * α * (r : ℝ) ^ D)).re := by
        refine Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
      rw [harg]
      generalize ∑ k ∈ Finset.Ico 1 M, ((M - k : ℕ) : ℝ) * (e ((k : ℝ) * α * (r : ℝ) ^ D)).re = S
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hconst : ∑ _r ∈ Finset.Icc 1 R, (1 : ℝ) = (R : ℝ) := by simp
    rw [hconst, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, Complex.re_sum]
  have hlower_L1 :
      (3 / 8 : ℝ) * (R : ℝ) ≤
        ∑ k ∈ Finset.Ico 1 M, ‖∑ r ∈ Finset.Icc 1 R, e ((k : ℝ) * α * (r : ℝ) ^ D)‖ := by
    have h1 : (3 / 4 : ℝ) * (R : ℝ) ≤
        (2 / (M : ℝ)) * (-(∑ k ∈ Finset.Ico 1 M,
          ((M - k : ℕ) : ℝ) * (∑ r ∈ Finset.Icc 1 R, e ((k : ℝ) * α * (r : ℝ) ^ D)).re)) := by
      linarith [hsum_le, hsum_eq]
    have h2 : (2 / (M : ℝ)) * (-(∑ k ∈ Finset.Ico 1 M,
          ((M - k : ℕ) : ℝ) * (∑ r ∈ Finset.Icc 1 R, e ((k : ℝ) * α * (r : ℝ) ^ D)).re)) ≤
        2 * ∑ k ∈ Finset.Ico 1 M, ‖∑ r ∈ Finset.Icc 1 R, e ((k : ℝ) * α * (r : ℝ) ^ D)‖ := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      set S : ℂ := ∑ r ∈ Finset.Icc 1 R, e ((k : ℝ) * α * (r : ℝ) ^ D)
      have hre : -S.re ≤ ‖S‖ := by
        have := Complex.abs_re_le_norm S
        linarith [neg_le_abs S.re]
      have hcoeff : ((M - k : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < (M : ℝ))]
        exact_mod_cast Nat.sub_le M k
      have hcoeff0 : 0 ≤ ((M - k : ℕ) : ℝ) / (M : ℝ) := by positivity
      calc (2 / (M : ℝ)) * -(((M - k : ℕ) : ℝ) * S.re)
          = 2 * (((M - k : ℕ) : ℝ) / (M : ℝ)) * (-S.re) := by ring
        _ ≤ 2 * (((M - k : ℕ) : ℝ) / (M : ℝ)) * ‖S‖ := by gcongr
        _ ≤ 2 * 1 * ‖S‖ := by gcongr
        _ = 2 * ‖S‖ := by ring
    linarith
  by_contra hno
  push Not at hno
  have hM2 : 2 ≤ M := by
    have : 4 ≤ Q ^ 2 := by nlinarith
    omega
  have hcard_lt : ((Finset.Ico 1 M).card : ℝ) < (M : ℝ) := by
    rw [Nat.card_Ico]
    have : M - 1 < M := by omega
    exact_mod_cast this
  have hbound : ∑ k ∈ Finset.Ico 1 M, ‖∑ r ∈ Finset.Icc 1 R, e ((k : ℝ) * α * (r : ℝ) ^ D)‖ ≤
      ((Finset.Ico 1 M).card : ℝ) * (3 * (R : ℝ) / (8 * (Q : ℝ) ^ 2)) := by
    calc ∑ k ∈ Finset.Ico 1 M, ‖∑ r ∈ Finset.Icc 1 R, e ((k : ℝ) * α * (r : ℝ) ^ D)‖
        ≤ ∑ _k ∈ Finset.Ico 1 M, (3 * (R : ℝ) / (8 * (Q : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun k hk => (hno k hk).le
      _ = ((Finset.Ico 1 M).card : ℝ) * (3 * (R : ℝ) / (8 * (Q : ℝ) ^ 2)) := by simp
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hstrict : ((Finset.Ico 1 M).card : ℝ) * (3 * (R : ℝ) / (8 * (Q : ℝ) ^ 2)) <
      (M : ℝ) * (3 * (R : ℝ) / (8 * (Q : ℝ) ^ 2)) :=
    mul_lt_mul_of_pos_right hcard_lt (by positivity)
  have heq : (M : ℝ) * (3 * (R : ℝ) / (8 * (Q : ℝ) ^ 2)) = (3 / 8 : ℝ) * (R : ℝ) := by
    rw [hMR]
    field_simp
  linarith

/- ### Section 2: General iterated Weyl differencing -/

private lemma weyl_step_eq (L : ℕ) (f : ℕ → ℝ) :
    ‖∑ r ∈ Finset.Icc 1 L, e (f r)‖ ^ 2 =
      (L : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 L,
        (∑ r ∈ Finset.Icc 1 (L - h), e (f (r + h) - f r)).re := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm (e _), norm_sq_add_complex, ih, norm_e, one_pow]
    have hcross :
        ((∑ r ∈ Finset.Icc 1 L, e (f r)) * starRingEnd ℂ (e (f (L + 1)))).re =
        ∑ h ∈ Finset.Ico 1 (L + 1), (e (f (L + 1) - f (L + 1 - h))).re := by
      rw [conj_e, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_nbij (fun r => L + 1 - r) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        simp only [Finset.mem_Ico]
        omega
      · intro r₁ hr₁ r₂ hr₂ h
        simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
        dsimp only at h
        omega
      · intro h hh
        simp only [Finset.mem_coe, Finset.mem_Ico] at hh
        refine ⟨L + 1 - h, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, ?_⟩
        dsimp only
        omega
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        rw [← e_add, ← re_e_neg]
        congr 2
        have hrr : L + 1 - (L + 1 - r) = r := by omega
        rw [hrr]
        ring
    rw [hcross]
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    · have hIco : Finset.Ico 1 (L + 1) = insert L (Finset.Ico 1 L) := by
        ext a; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hL1 : L + 1 - L = 1 := by omega
      have hIcc1 : Finset.Icc 1 (L + 1 - L) = {1} := by rw [hL1]; rfl
      rw [hIcc1, Finset.sum_singleton, hL1, show 1 + L = L + 1 by omega]
      have hsum :
          ∑ h ∈ Finset.Ico 1 L, (∑ r ∈ Finset.Icc 1 (L + 1 - h), e (f (r + h) - f r)).re =
          ∑ h ∈ Finset.Ico 1 L, (∑ r ∈ Finset.Icc 1 (L - h), e (f (r + h) - f r)).re +
          ∑ h ∈ Finset.Ico 1 L, (e (f (L + 1) - f (L + 1 - h))).re := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h hh => ?_
        simp only [Finset.mem_Ico] at hh
        have hIcc' : Finset.Icc 1 (L + 1 - h) = insert (L + 1 - h) (Finset.Icc 1 (L - h)) := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc', Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Complex.add_re]
        rw [show L + 1 - h + h = L + 1 by omega]
        ring
      rw [hsum]
      push_cast
      ring

private lemma weyl_step_le {L N : ℕ} (hLN : L ≤ N) (f : ℕ → ℝ) :
    ‖∑ r ∈ Finset.Icc 1 L, e (f r)‖ ^ 2 ≤
      (N : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 N, ‖∑ r ∈ Finset.Icc 1 (L - h), e (f (r + h) - f r)‖ := by
  have h1 : ‖∑ r ∈ Finset.Icc 1 L, e (f r)‖ ^ 2 ≤
      (L : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 L, ‖∑ r ∈ Finset.Icc 1 (L - h), e (f (r + h) - f r)‖ := by
    rw [weyl_step_eq]
    gcongr with h _
    exact Complex.re_le_norm _
  have hsub : Finset.Ico 1 L ⊆ Finset.Ico 1 N := by
    intro h hh
    simp only [Finset.mem_Ico] at hh ⊢
    omega
  have hsum : ∑ h ∈ Finset.Ico 1 L, ‖∑ r ∈ Finset.Icc 1 (L - h), e (f (r + h) - f r)‖ ≤
      ∑ h ∈ Finset.Ico 1 N, ‖∑ r ∈ Finset.Icc 1 (L - h), e (f (r + h) - f r)‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
  have hLNR : (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hLN
  linarith

private def iterDiff : ∀ {j : ℕ}, (Fin j → ℕ) → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, _, f => f
  | j + 1, h, f => fun r =>
      iterDiff (fun i => h i.castSucc) f (r + h (Fin.last j)) -
      iterDiff (fun i => h i.castSucc) f r

private lemma iterDiff_snoc {j : ℕ} (h : Fin j → ℕ) (x : ℕ) (f : ℕ → ℝ) (r : ℕ) :
    iterDiff (Fin.snoc h x) f r = iterDiff h f (r + x) - iterDiff h f r := by
  simp only [iterDiff, Fin.snoc_castSucc, Fin.snoc_last]

private lemma sum_piFinset_succ {j : ℕ} (s : Finset ℕ) (g : (Fin (j + 1) → ℕ) → ℝ) :
    ∑ h ∈ Fintype.piFinset (fun _ : Fin (j + 1) => s), g h =
      ∑ h ∈ Fintype.piFinset (fun _ : Fin j => s), ∑ x ∈ s, g (Fin.snoc h x) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : (Fin j → ℕ) × ℕ => Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa only [Fin.snoc_last] using hp.2
    · intro k
      simpa only [Fin.snoc_castSucc] using hp.1 k
  · intro p₁ _ p₂ _ heq
    dsimp only at heq
    ext i
    · have h1 := congrFun heq i.castSucc
      simpa only [Fin.snoc_castSucc] using h1
    · have h2 := congrFun heq (Fin.last j)
      simpa only [Fin.snoc_last] using h2
  · intro h hh
    simp only [Finset.mem_coe, Fintype.mem_piFinset] at hh
    refine ⟨(fun i => h i.castSucc, h (Fin.last j)), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset]
      exact ⟨fun i => hh i.castSucc, hh (Fin.last j)⟩
    · dsimp only
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]
      · intro k; simp only [Fin.snoc_castSucc]
  · intro _ _; rfl

private lemma card_piFinset_const (j : ℕ) (s : Finset ℕ) :
    (Fintype.piFinset (fun _ : Fin j => s)).card = s.card ^ j := by
  induction j with
  | zero =>
    have h1 : Fintype.piFinset (fun _ : Fin 0 => s) = {Fin.elim0} := by
      ext f
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · intro _ i; exact Fin.elim0 i
    rw [h1, Finset.card_singleton, pow_zero]
  | succ j ih =>
    have hsum : ((Fintype.piFinset (fun _ : Fin (j + 1) => s)).card : ℝ) =
        ((s.card ^ (j + 1) : ℕ) : ℝ) := by
      have h1 := sum_piFinset_succ (j := j) s (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      rw [h1, ih]
      push_cast
      ring
    exact_mod_cast hsum

private lemma weyl_iter_le (j L : ℕ) (hL : 1 ≤ L) (f : ℕ → ℝ) :
    ‖∑ r ∈ Finset.Icc 1 L, e (f r)‖ ^ (2 ^ j) ≤
      (4 : ℝ) ^ (2 ^ j - 1) * (L : ℝ) ^ (2 ^ j - 1) +
      (4 : ℝ) ^ (2 ^ j - 1) * (L : ℝ) ^ (2 ^ j - j - 1) *
        ∑ h ∈ Fintype.piFinset (fun _ : Fin j => Finset.Ico 1 L),
          ‖∑ r ∈ Finset.Icc 1 (L - ∑ i, h i), e (iterDiff h f r)‖ := by
  have hLR : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  induction j with
  | zero =>
    have hpi : Fintype.piFinset (fun _ : Fin 0 => Finset.Ico 1 L) = {Fin.elim0} := by
      ext h
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · intro _ i; exact Fin.elim0 i
    rw [hpi, Finset.sum_singleton]
    simp only [pow_zero, Nat.sub_self, pow_one, one_mul, Finset.univ_eq_empty, Finset.sum_empty,
      Nat.sub_zero, iterDiff]
    linarith [show (0 : ℝ) ≤ 1 by norm_num]
  | succ j ih =>
    set P : Finset (Fin j → ℕ) := Fintype.piFinset (fun _ : Fin j => Finset.Ico 1 L)
    set T : ℝ := ∑ h ∈ P, ‖∑ r ∈ Finset.Icc 1 (L - ∑ i, h i), e (iterDiff h f r)‖
    set A : ℝ := (4 : ℝ) ^ (2 ^ j - 1) * (L : ℝ) ^ (2 ^ j - 1)
    set B : ℝ := (4 : ℝ) ^ (2 ^ j - 1) * (L : ℝ) ^ (2 ^ j - j - 1) * T
    have hpow2 : ‖∑ r ∈ Finset.Icc 1 L, e (f r)‖ ^ (2 ^ (j + 1)) =
        (‖∑ r ∈ Finset.Icc 1 L, e (f r)‖ ^ (2 ^ j)) ^ 2 := by
      rw [← pow_mul, pow_succ]
    have hsq_le : (‖∑ r ∈ Finset.Icc 1 L, e (f r)‖ ^ (2 ^ j)) ^ 2 ≤ (A + B) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ih 2
    have hAB_sq : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
      nlinarith [sq_nonneg (A - B)]
    -- Cauchy-Schwarz on T
    have hcard_P : (P.card : ℝ) ≤ (L : ℝ) ^ j := by
      have hc : P.card = (Finset.Ico 1 L).card ^ j := card_piFinset_const j (Finset.Ico 1 L)
      rw [hc, Nat.card_Ico]
      exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le L 1) j
    have hT_sq : T ^ 2 ≤ (L : ℝ) ^ j * ∑ h ∈ P,
        ‖∑ r ∈ Finset.Icc 1 (L - ∑ i, h i), e (iterDiff h f r)‖ ^ 2 := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := P)
        (f := fun h => ‖∑ r ∈ Finset.Icc 1 (L - ∑ i, h i), e (iterDiff h f r)‖)
      have hsum_nn : 0 ≤ ∑ h ∈ P,
          ‖∑ r ∈ Finset.Icc 1 (L - ∑ i, h i), e (iterDiff h f r)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact hcs.trans (mul_le_mul_of_nonneg_right hcard_P hsum_nn)
    -- Apply one-step Weyl squaring to each inner sum
    set T' : ℝ := ∑ h ∈ Fintype.piFinset (fun _ : Fin (j + 1) => Finset.Ico 1 L),
        ‖∑ r ∈ Finset.Icc 1 (L - ∑ i, h i), e (iterDiff h f r)‖
    have hsum_sq : ∑ h ∈ P, ‖∑ r ∈ Finset.Icc 1 (L - ∑ i, h i), e (iterDiff h f r)‖ ^ 2 ≤
        (L : ℝ) ^ (j + 1) + 2 * T' := by
      have hpoint : ∀ h ∈ P,
          ‖∑ r ∈ Finset.Icc 1 (L - ∑ i, h i), e (iterDiff h f r)‖ ^ 2 ≤
            (L : ℝ) + 2 * ∑ x ∈ Finset.Ico 1 L,
              ‖∑ r ∈ Finset.Icc 1 (L - ∑ i, Fin.snoc h x i), e (iterDiff (Fin.snoc h x) f r)‖ := by
        intro h _
        have hstep := weyl_step_le (Nat.sub_le L (∑ i, h i)) (iterDiff h f)
        refine hstep.trans_eq ?_
        congr 2
        refine Finset.sum_congr rfl fun x _ => ?_
        have hsub_eq : L - ∑ i, h i - x = L - ∑ i, Fin.snoc h x i := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          omega
        rw [hsub_eq]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [iterDiff_snoc]
      have hsum1 := Finset.sum_le_sum hpoint
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
      have hT'_eq : ∑ h ∈ P, ∑ x ∈ Finset.Ico 1 L,
          ‖∑ r ∈ Finset.Icc 1 (L - ∑ i, Fin.snoc h x i), e (iterDiff (Fin.snoc h x) f r)‖ = T' :=
        (sum_piFinset_succ (j := j) (Finset.Ico 1 L)
          (fun h => ‖∑ r ∈ Finset.Icc 1 (L - ∑ i, h i), e (iterDiff h f r)‖)).symm
      rw [hT'_eq] at hsum1
      have hconst : ∑ _h ∈ P, (L : ℝ) ≤ (L : ℝ) ^ (j + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, pow_succ]
        exact mul_le_mul_of_nonneg_right hcard_P (by positivity)
      linarith
    -- Exponent arithmetic
    have hj_le : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    have hpow2_ge : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h4_exp : (2 ^ j - 1) * 2 + 1 = 2 ^ (j + 1) - 1 := by
      have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
      omega
    have hA_term : 2 * A ^ 2 ≤ (1 / 2 : ℝ) * ((4 : ℝ) ^ (2 ^ (j + 1) - 1) * (L : ℝ) ^ (2 ^ (j + 1) - 1)) := by
      have hLexp : (L : ℝ) ^ ((2 ^ j - 1) * 2) ≤ (L : ℝ) ^ (2 ^ (j + 1) - 1) :=
        pow_le_pow_right₀ hLR (by
          have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
          omega)
      have h4eq : (4 : ℝ) ^ (2 ^ (j + 1) - 1) = 4 * ((4 : ℝ) ^ (2 ^ j - 1)) ^ 2 := by
        rw [← pow_mul, ← h4_exp, pow_succ, mul_comm]
      calc 2 * A ^ 2
          = 2 * ((4 : ℝ) ^ (2 ^ j - 1)) ^ 2 * (L : ℝ) ^ ((2 ^ j - 1) * 2) := by
            simp only [A]; rw [mul_pow, ← pow_mul]; ring
        _ ≤ 2 * ((4 : ℝ) ^ (2 ^ j - 1)) ^ 2 * (L : ℝ) ^ (2 ^ (j + 1) - 1) := by gcongr
        _ = (1 / 2 : ℝ) * ((4 : ℝ) ^ (2 ^ (j + 1) - 1) * (L : ℝ) ^ (2 ^ (j + 1) - 1)) := by
            rw [h4eq]; ring
    have hB_term : 2 * B ^ 2 ≤
        (1 / 2 : ℝ) * ((4 : ℝ) ^ (2 ^ (j + 1) - 1) * (L : ℝ) ^ (2 ^ (j + 1) - 1)) +
        (4 : ℝ) ^ (2 ^ (j + 1) - 1) * (L : ℝ) ^ (2 ^ (j + 1) - (j + 1) - 1) * T' := by
      have h4eq : (4 : ℝ) ^ (2 ^ (j + 1) - 1) = 4 * ((4 : ℝ) ^ (2 ^ j - 1)) ^ 2 := by
        rw [← pow_mul, ← h4_exp, pow_succ, mul_comm]
      have hL1 : (L : ℝ) ^ ((2 ^ j - j - 1) * 2) * (L : ℝ) ^ j * (L : ℝ) ^ (j + 1) =
          (L : ℝ) ^ (2 ^ (j + 1) - 1) := by
        rw [← pow_add, ← pow_add]
        congr 1
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
        omega
      have hL2 : (L : ℝ) ^ ((2 ^ j - j - 1) * 2) * (L : ℝ) ^ j =
          (L : ℝ) ^ (2 ^ (j + 1) - (j + 1) - 1) := by
        rw [← pow_add]
        congr 1
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
        omega
      have hT_bound : T ^ 2 ≤ (L : ℝ) ^ j * ((L : ℝ) ^ (j + 1) + 2 * T') :=
        hT_sq.trans (mul_le_mul_of_nonneg_left hsum_sq (by positivity))
      calc 2 * B ^ 2
          = 2 * ((4 : ℝ) ^ (2 ^ j - 1)) ^ 2 * (L : ℝ) ^ ((2 ^ j - j - 1) * 2) * T ^ 2 := by
            simp only [B]; rw [mul_pow, mul_pow, ← pow_mul]; ring
        _ ≤ 2 * ((4 : ℝ) ^ (2 ^ j - 1)) ^ 2 * (L : ℝ) ^ ((2 ^ j - j - 1) * 2) *
              ((L : ℝ) ^ j * ((L : ℝ) ^ (j + 1) + 2 * T')) := by gcongr
        _ = 2 * ((4 : ℝ) ^ (2 ^ j - 1)) ^ 2 *
              ((L : ℝ) ^ ((2 ^ j - j - 1) * 2) * (L : ℝ) ^ j * (L : ℝ) ^ (j + 1)) +
            4 * ((4 : ℝ) ^ (2 ^ j - 1)) ^ 2 *
              ((L : ℝ) ^ ((2 ^ j - j - 1) * 2) * (L : ℝ) ^ j) * T' := by ring
        _ = (1 / 2 : ℝ) * ((4 : ℝ) ^ (2 ^ (j + 1) - 1) * (L : ℝ) ^ (2 ^ (j + 1) - 1)) +
            (4 : ℝ) ^ (2 ^ (j + 1) - 1) * (L : ℝ) ^ (2 ^ (j + 1) - (j + 1) - 1) * T' := by
            rw [hL1, hL2, h4eq]; ring
    rw [hpow2]
    linarith

/- ### Section 3: Iterated forward differences of monomials -/

private def evalPoly (c : ℕ → ℝ) (d : ℕ) (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), c k * (r : ℝ) ^ k

private lemma diff_pow_eq (k h r : ℕ) :
    ((r + h : ℕ) : ℝ) ^ k - (r : ℝ) ^ k =
      ∑ i ∈ Finset.range k, (r : ℝ) ^ i * (h : ℝ) ^ (k - i) * (k.choose i : ℝ) := by
  have h1 : ((r + h : ℕ) : ℝ) ^ k = ((r : ℝ) + (h : ℝ)) ^ k := by push_cast; rfl
  rw [h1, add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
  ring

private lemma diff_evalPoly (c : ℕ → ℝ) (d h : ℕ) :
    ∃ c' : ℕ → ℝ,
      (∀ r : ℕ, evalPoly c (d + 1) (r + h) - evalPoly c (d + 1) r = evalPoly c' d r) ∧
      c' d = ((d + 1 : ℕ) : ℝ) * (h : ℝ) * c (d + 1) := by
  let c' : ℕ → ℝ := fun i =>
    ∑ k ∈ Finset.Ico (i + 1) (d + 2), c k * (h : ℝ) ^ (k - i) * (k.choose i : ℝ)
  refine ⟨c', ?_, ?_⟩
  · intro r
    simp only [evalPoly, ← Finset.sum_sub_distrib]
    have hstep1 :
        ∑ k ∈ Finset.range (d + 2), (c k * ((r + h : ℕ) : ℝ) ^ k - c k * (r : ℝ) ^ k) =
        ∑ k ∈ Finset.range (d + 2),
          ∑ i ∈ Finset.range k, c k * (h : ℝ) ^ (k - i) * (k.choose i : ℝ) * (r : ℝ) ^ i := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_sub, diff_pow_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hstep1]
    have hswap :
        ∑ k ∈ Finset.range (d + 2),
          ∑ i ∈ Finset.range k, c k * (h : ℝ) ^ (k - i) * (k.choose i : ℝ) * (r : ℝ) ^ i =
        ∑ i ∈ Finset.range (d + 1),
          ∑ k ∈ Finset.Ico (i + 1) (d + 2),
            c k * (h : ℝ) ^ (k - i) * (k.choose i : ℝ) * (r : ℝ) ^ i := by
      let g : ℕ → ℕ → ℝ := fun k i => c k * (h : ℝ) ^ (k - i) * (k.choose i : ℝ) * (r : ℝ) ^ i
      have hL : ∑ k ∈ Finset.range (d + 2), ∑ i ∈ Finset.range k, g k i =
          ∑ k ∈ Finset.range (d + 2), ∑ i ∈ Finset.range (d + 1), if i < k then g k i else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_range] at hk
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
      have hR : ∑ i ∈ Finset.range (d + 1), ∑ k ∈ Finset.Ico (i + 1) (d + 2), g k i =
          ∑ i ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 2), if i < k then g k i else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_range] at hi
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
      rw [hL, hR, Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c', Finset.sum_mul]
  · simp only [c']
    have hIco : Finset.Ico (d + 1) (d + 2) = {d + 1} := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hIco, Finset.sum_singleton, show d + 1 - d = 1 by omega, pow_one,
      Nat.choose_succ_self_right]
    ring

private lemma iterDiff_evalPoly (D j : ℕ) (hj : j ≤ D) (c : ℕ → ℝ) (h : Fin j → ℕ) :
    ∃ c' : ℕ → ℝ,
      (∀ r : ℕ, iterDiff h (evalPoly c D) r = evalPoly c' (D - j) r) ∧
      c' (D - j) = (D.descFactorial j : ℝ) * (∏ i, (h i : ℝ)) * c D := by
  induction j with
  | zero =>
    refine ⟨c, ?_, ?_⟩
    · intro r; simp [iterDiff]
    · simp
  | succ j ih =>
    obtain ⟨c1, hc1_eval, hc1_top⟩ := ih (by omega) (fun i => h i.castSucc)
    have hDj : D - j = (D - (j + 1)) + 1 := by omega
    have hc1_eval' : ∀ r : ℕ, iterDiff (fun i => h i.castSucc) (evalPoly c D) r =
        evalPoly c1 ((D - (j + 1)) + 1) r := fun r => by rw [← hDj]; exact hc1_eval r
    obtain ⟨c2, hc2_eval, hc2_top⟩ := diff_evalPoly c1 (D - (j + 1)) (h (Fin.last j))
    refine ⟨c2, ?_, ?_⟩
    · intro r
      simp only [iterDiff]
      rw [hc1_eval' (r + h (Fin.last j)), hc1_eval' r, hc2_eval r]
    · rw [hc2_top, ← hDj, hc1_top, Fin.prod_univ_castSucc, Nat.descFactorial_succ]
      push_cast
      ring

private lemma iterDiff_monomial_norm_eq (D : ℕ) (hD : 1 ≤ D) (β : ℝ) (h : Fin (D - 1) → ℕ) (L : ℕ) :
    ‖∑ r ∈ Finset.Icc 1 L, e (iterDiff h (fun n => β * (n : ℝ) ^ D) r)‖ =
      ‖∑ r ∈ Finset.Icc 1 L, e (((D.factorial : ℝ) * β * ∏ i, (h i : ℝ)) * (r : ℝ))‖ := by
  let c : ℕ → ℝ := fun k => if k = D then β else 0
  have hfun : (fun n : ℕ => β * (n : ℝ) ^ D) = evalPoly c D := by
    ext n
    simp only [evalPoly, c]
    rw [Finset.sum_eq_single D]
    · simp
    · intro k _ hk; simp [hk]
    · intro hmem; simp only [Finset.mem_range] at hmem; omega
  rw [hfun]
  obtain ⟨c', hc'_eval, hc'_top⟩ := iterDiff_evalPoly D (D - 1) (Nat.sub_le D 1) c h
  have hD1 : D - (D - 1) = 1 := by omega
  have hdesc : D.descFactorial (D - 1) = D.factorial := by
    have h1 := Nat.descFactorial_succ D (D - 1)
    rw [show D - 1 + 1 = D by omega, Nat.descFactorial_self, hD1, one_mul] at h1
    exact h1.symm
  have hc'_1 : c' 1 = (D.factorial : ℝ) * β * ∏ i, (h i : ℝ) := by
    have hc'_top' : c' 1 = (D.descFactorial (D - 1) : ℝ) * (∏ i, (h i : ℝ)) * c D := by
      rwa [hD1] at hc'_top
    rw [hc'_top', hdesc]
    simp only [c, ite_true]
    ring
  have hsum_eq : ∑ r ∈ Finset.Icc 1 L, e (iterDiff h (evalPoly c D) r) =
      e (c' 0) * ∑ r ∈ Finset.Icc 1 L, e (((D.factorial : ℝ) * β * ∏ i, (h i : ℝ)) * (r : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hc'_eval r, hD1, ← e_add]
    congr 1
    simp only [evalPoly, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one, hc'_1]
  rw [hsum_eq, norm_mul, norm_e, one_mul]

/- ### Section 4: Elementary divisor bound and tuple counting -/

private lemma card_divisors_prime_pow_le {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card ≤ e + 1 := by
  have hsub : (p ^ e).divisors ⊆ (Finset.range (e + 1)).image (fun i => p ^ i) := by
    intro d hd
    rw [Nat.mem_divisors_prime_pow hp] at hd
    rcases hd with ⟨i, hi, rfl⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  calc (p ^ e).divisors.card
      ≤ ((Finset.range (e + 1)).image (fun i => p ^ i)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (e + 1)).card := Finset.card_image_le
    _ = e + 1 := Finset.card_range (e + 1)

private lemma prime_pow_divisor_ineq {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (e : ℕ) :
    (e + 1) ^ k ≤ (if p < 2 ^ k then k ^ k else 1) * p ^ e := by
  have hp2 : 2 ≤ p := hp.two_le
  split_ifs with hlt
  · set q := e / k
    have hq_le : q * k ≤ e := Nat.div_mul_le_self e k
    have he_lt : e + 1 ≤ k * (q + 1) := by
      have hdm := Nat.div_add_mod e k
      have hmlt := Nat.mod_lt e (by omega : 0 < k)
      have : k * q + e % k = e := hdm
      nlinarith
    have hq_pow : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
    have h1 : e + 1 ≤ k * 2 ^ q := he_lt.trans (Nat.mul_le_mul_left k hq_pow)
    calc (e + 1) ^ k
        ≤ (k * 2 ^ q) ^ k := Nat.pow_le_pow_left h1 k
      _ = k ^ k * 2 ^ (q * k) := by rw [mul_pow, ← pow_mul]
      _ ≤ k ^ k * 2 ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hq_le)
      _ ≤ k ^ k * p ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp2 e)
  · push Not at hlt
    rw [one_mul]
    have h1 : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
    calc (e + 1) ^ k
        ≤ (2 ^ e) ^ k := Nat.pow_le_pow_left h1 k
      _ = (2 ^ k) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ p ^ e := Nat.pow_le_pow_left hlt e

private lemma card_divisors_pow_le_aux (k : ℕ) (hk : 1 ≤ k) :
    ∀ n : ℕ, 1 ≤ n →
      n.divisors.card ^ k ≤
        (k ^ k) ^ (((Finset.range (2 ^ k)).filter (fun p => p.Prime ∧ p ∣ n)).card) * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp only [Nat.divisors_one, Finset.card_singleton, one_pow, mul_one]
      exact Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hk)
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      set e := n.factorization p
      set m := ordCompl[p] n
      have hnm : p ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hm_pos : 1 ≤ m := Nat.ordCompl_pos p (by omega)
      have hcop_pm : Nat.Coprime p m := Nat.coprime_ordCompl hp (by omega)
      have hcop : Nat.Coprime (p ^ e) m := hcop_pm.pow_left e
      have he_pos : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        rw [he0, pow_zero, one_mul] at hnm
        have hdvd_m : p ∣ m := hnm.symm ▸ hp_dvd
        have := hcop_pm.gcd_eq_one
        have hd1 : p ∣ Nat.gcd p m := Nat.dvd_gcd dvd_rfl hdvd_m
        rw [this] at hd1
        have := Nat.le_of_dvd (by norm_num) hd1
        have := hp.two_le
        omega
      have hpe_ge2 : 2 ≤ p ^ e := by
        have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_pos
        rw [pow_one] at h1
        exact hp.two_le.trans h1
      have hm_lt : m < n := by
        have : 2 * m ≤ p ^ e * m := Nat.mul_le_mul_right m hpe_ge2
        omega
      have hm_ih := ih m hm_lt hm_pos
      have hdiv_mul : n.divisors.card = (p ^ e).divisors.card * m.divisors.card := by
        rw [← hnm]
        exact hcop.card_divisors_mul
      have hdiv_pe : (p ^ e).divisors.card ≤ e + 1 := card_divisors_prime_pow_le hp e
      have hpe_bound := prime_pow_divisor_ineq hp hk e
      set Sm := (Finset.range (2 ^ k)).filter (fun q => q.Prime ∧ q ∣ m)
      set Sn := (Finset.range (2 ^ k)).filter (fun q => q.Prime ∧ q ∣ n)
      have hSm_sub : Sm ⊆ Sn := by
        intro q hq
        simp only [Sm, Sn, Finset.mem_filter, Finset.mem_range] at hq ⊢
        exact ⟨hq.1, hq.2.1, hq.2.2.trans (hnm ▸ dvd_mul_left m (p ^ e))⟩
      have hp_not_Sm : p ∉ Sm := by
        intro hmem
        simp only [Sm, Finset.mem_filter] at hmem
        have hd1 : p ∣ Nat.gcd p m := Nat.dvd_gcd dvd_rfl hmem.2.2
        rw [hcop_pm.gcd_eq_one] at hd1
        have := Nat.le_of_dvd (by norm_num) hd1
        have := hp.two_le
        omega
      by_cases hp_lt : p < 2 ^ k
      · simp only [hp_lt, ite_true] at hpe_bound
        have hp_Sn : p ∈ Sn := by
          simp only [Sn, Finset.mem_filter, Finset.mem_range]
          exact ⟨hp_lt, hp, hp_dvd⟩
        have hcard_lt : Sm.card + 1 ≤ Sn.card := by
          have hsub' : insert p Sm ⊆ Sn := Finset.insert_subset_iff.2 ⟨hp_Sn, hSm_sub⟩
          have h1 := Finset.card_le_card hsub'
          rw [Finset.card_insert_of_notMem hp_not_Sm] at h1
          exact h1
        have hkk_pos : 1 ≤ k ^ k := Nat.one_le_pow k k (by omega)
        calc n.divisors.card ^ k
            = (p ^ e).divisors.card ^ k * m.divisors.card ^ k := by rw [hdiv_mul, mul_pow]
          _ ≤ (e + 1) ^ k * ((k ^ k) ^ Sm.card * m) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hdiv_pe k) hm_ih
          _ ≤ (k ^ k * p ^ e) * ((k ^ k) ^ Sm.card * m) := Nat.mul_le_mul_right _ hpe_bound
          _ = (k ^ k) ^ (Sm.card + 1) * (p ^ e * m) := by rw [pow_succ]; ring
          _ ≤ (k ^ k) ^ Sn.card * n := by
              rw [hnm]
              exact Nat.mul_le_mul_right n (Nat.pow_le_pow_right hkk_pos hcard_lt)
      · simp only [hp_lt, ite_false, one_mul] at hpe_bound
        have hcard_le : Sm.card ≤ Sn.card := Finset.card_le_card hSm_sub
        have hkk_pos : 1 ≤ k ^ k := Nat.one_le_pow k k (by omega)
        calc n.divisors.card ^ k
            = (p ^ e).divisors.card ^ k * m.divisors.card ^ k := by rw [hdiv_mul, mul_pow]
          _ ≤ (e + 1) ^ k * ((k ^ k) ^ Sm.card * m) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hdiv_pe k) hm_ih
          _ ≤ p ^ e * ((k ^ k) ^ Sm.card * m) := Nat.mul_le_mul_right _ hpe_bound
          _ = (k ^ k) ^ Sm.card * (p ^ e * m) := by ring
          _ ≤ (k ^ k) ^ Sn.card * n := by
              rw [hnm]
              exact Nat.mul_le_mul_right n (Nat.pow_le_pow_right hkk_pos hcard_le)

private lemma card_divisors_pow_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    n.divisors.card ^ k ≤ (k ^ (2 ^ k)) ^ k * n := by
  have h1 := card_divisors_pow_le_aux k hk n hn
  have hcard : ((Finset.range (2 ^ k)).filter (fun p => p.Prime ∧ p ∣ n)).card ≤ 2 ^ k := by
    calc ((Finset.range (2 ^ k)).filter (fun p => p.Prime ∧ p ∣ n)).card
        ≤ (Finset.range (2 ^ k)).card := Finset.card_filter_le _ _
      _ = 2 ^ k := Finset.card_range _
  have hkk : 1 ≤ k ^ k := Nat.one_le_pow k k (by omega)
  have hpow : (k ^ k) ^ (((Finset.range (2 ^ k)).filter (fun p => p.Prime ∧ p ∣ n)).card) ≤
      (k ^ (2 ^ k)) ^ k := by
    calc (k ^ k) ^ (((Finset.range (2 ^ k)).filter (fun p => p.Prime ∧ p ∣ n)).card)
        ≤ (k ^ k) ^ (2 ^ k) := Nat.pow_le_pow_right hkk hcard
      _ = (k ^ (2 ^ k)) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
  exact h1.trans (Nat.mul_le_mul_right n hpow)

private lemma card_tuples_prod_eq_le : ∀ (j R u : ℕ), 1 ≤ j → 1 ≤ u →
    ((Fintype.piFinset (fun _ : Fin j => Finset.Ico 1 R)).filter (fun h => ∏ i, h i = u)).card ≤
      u.divisors.card ^ (j - 1) := by
  intro j
  induction j with
  | zero => intro _ _ hj; omega
  | succ j ih =>
    intro R u _ hu
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [Nat.sub_self, pow_zero]
      refine Finset.card_le_one.2 ?_
      intro h₁ hh₁ h₂ hh₂
      simp only [Finset.mem_filter] at hh₁ hh₂
      ext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      have e1 : h₁ 0 = u := by simpa using hh₁.2
      have e2 : h₂ 0 = u := by simpa using hh₂.2
      exact e1.trans e2.symm
    · set A := (Fintype.piFinset (fun _ : Fin (j + 1) => Finset.Ico 1 R)).filter
        (fun h => ∏ i, h i = u)
      have hmaps : ∀ h ∈ A, h (Fin.last j) ∈ u.divisors := by
        intro h hh
        simp only [A, Finset.mem_filter] at hh
        rw [Nat.mem_divisors]
        refine ⟨?_, by omega⟩
        have hprod := hh.2
        rw [Fin.prod_univ_castSucc] at hprod
        exact ⟨∏ i : Fin j, h i.castSucc, by linarith⟩
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfiber : ∀ d ∈ u.divisors,
          ∑ _h ∈ A.filter (fun h => h (Fin.last j) = d), (1 : ℕ) ≤ u.divisors.card ^ (j - 1) := by
        intro d hd
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        rw [Nat.mem_divisors] at hd
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
        set B := (Fintype.piFinset (fun _ : Fin j => Finset.Ico 1 R)).filter
          (fun g => ∏ i, g i = u / d)
        have hcard_le : (A.filter (fun h => h (Fin.last j) = d)).card ≤ B.card := by
          refine Finset.card_le_card_of_injOn (fun h i => h i.castSucc) ?_ ?_
          · intro h hh
            simp only [A, B, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hh ⊢
            refine ⟨fun i => hh.1.1 i.castSucc, ?_⟩
            have hprod := hh.1.2
            rw [Fin.prod_univ_castSucc, hh.2] at hprod
            exact Nat.eq_div_of_mul_eq_left hd_pos.ne' hprod
          · intro h₁ hh₁ h₂ hh₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hh₁ hh₂
            ext i
            refine Fin.lastCases ?_ ?_ i
            · exact hh₁.2.trans hh₂.2.symm
            · intro k; exact congrFun heq k
        have hud_pos : 1 ≤ u / d := by
          rcases hd.1 with ⟨q, hq⟩
          have hq0 : q ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hq; omega
          have hdiv : u / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd_pos]
          omega
        have hih := ih R (u / d) hj hud_pos
        have hdiv_le : (u / d).divisors.card ≤ u.divisors.card := by
          refine Finset.card_le_card ?_
          intro x hx
          rw [Nat.mem_divisors] at hx ⊢
          exact ⟨hx.1.trans (Nat.div_dvd_of_dvd hd.1), by omega⟩
        exact hcard_le.trans (hih.trans (Nat.pow_le_pow_left hdiv_le (j - 1)))
      calc ∑ d ∈ u.divisors, ∑ _h ∈ A.filter (fun h => h (Fin.last j) = d), (1 : ℕ)
          ≤ ∑ _d ∈ u.divisors, u.divisors.card ^ (j - 1) := Finset.sum_le_sum hfiber
        _ = u.divisors.card * u.divisors.card ^ (j - 1) := by simp
        _ = u.divisors.card ^ j := by
            rw [← pow_succ', show j - 1 + 1 = j by omega]

/- ### Section 5: Harmonic log bound and residue-block sum -/

private lemma sum_inv_Icc_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, ((k : ℝ))⁻¹ ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · simp
    · have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hih := ih hn1
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hn1R : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog_step : (((n + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hratio : (0 : ℝ) < (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
        have hle := Real.log_le_sub_one_of_pos hratio
        rw [Real.log_div hnR.ne' hn1R.ne'] at hle
        have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(((n + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast
          field_simp
          ring
        linarith
      linarith

private lemma sum_inv_Ico_le_one_add_log (q : ℕ) (hq : 1 ≤ q) :
    ∑ v ∈ Finset.Ico 1 q, ((v : ℝ))⁻¹ ≤ 1 + Real.log (q : ℝ) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp
  · have hEq : Finset.Ico 1 q = Finset.Icc 1 (q - 1) := by
      ext a; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hEq]
    have h1 := sum_inv_Icc_le_one_add_log (q - 1) (by omega)
    have hlog : Real.log ((q - 1 : ℕ) : ℝ) ≤ Real.log (q : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < q - 1 by omega))
        (by exact_mod_cast Nat.sub_le q 1)
    linarith

private lemma abs_int_sub_mul_ge_min_emod (x : ℤ) {q : ℕ} (hq : 0 < q) (z : ℤ) :
    ((min ((x % (q : ℤ)).toNat) (q - (x % (q : ℤ)).toNat) : ℕ) : ℝ) ≤
      |(x : ℝ) - (z : ℝ) * (q : ℝ)| := by
  set r : ℤ := x % (q : ℤ) with hr_def
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hr0 : 0 ≤ r := Int.emod_nonneg x hqZ.ne'
  have hrlt : r < (q : ℤ) := Int.emod_lt_of_pos x hqZ
  have hdiv : (q : ℤ) * (x / (q : ℤ)) + r = x := Int.mul_ediv_add_emod x (q : ℤ)
  have hr_nat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hr_nat_lt : r.toNat < q := by omega
  set d : ℤ := x / (q : ℤ) - z
  have hdiff : x - z * (q : ℤ) = d * (q : ℤ) + r := by linarith
  have hI : ((min r.toNat (q - r.toNat) : ℕ) : ℤ) ≤ |x - z * (q : ℤ)| := by
    rw [hdiff]
    rcases le_or_gt 0 d with hd | hd
    · have h1 : r ≤ d * (q : ℤ) + r := by nlinarith
      have h2 : ((min r.toNat (q - r.toNat) : ℕ) : ℤ) ≤ r := by
        have := Nat.min_le_left r.toNat (q - r.toNat)
        omega
      have h3 : 0 ≤ d * (q : ℤ) + r := by linarith
      rw [abs_of_nonneg h3]
      linarith
    · have hd1 : d ≤ -1 := by omega
      have h1 : (q : ℤ) - r ≤ -(d * (q : ℤ) + r) := by nlinarith
      have h2 : ((min r.toNat (q - r.toNat) : ℕ) : ℤ) ≤ (q : ℤ) - r := by
        have := Nat.min_le_right r.toNat (q - r.toNat)
        omega
      have h3 : d * (q : ℤ) + r < 0 := by nlinarith
      rw [abs_of_neg h3]
      linarith
  have hR : ((((min r.toNat (q - r.toNat) : ℕ) : ℤ) : ℝ)) ≤ ((|x - z * (q : ℤ)| : ℤ) : ℝ) := by
    exact_mod_cast hI
  simpa only [Int.cast_natCast, Int.cast_abs, Int.cast_sub, Int.cast_mul] using hR

private noncomputable def linBound (R : ℕ) (γ : ℝ) (u : ℕ) : ℝ :=
  if |(u : ℝ) * γ - round ((u : ℝ) * γ)| = 0 then (R : ℝ)
  else min (R : ℝ) (2 * |(u : ℝ) * γ - round ((u : ℝ) * γ)|)⁻¹

private lemma linBound_nonneg (R : ℕ) (γ : ℝ) (u : ℕ) : 0 ≤ linBound R γ u := by
  unfold linBound
  split_ifs
  · positivity
  · exact le_min (by positivity) (by positivity)

private lemma norm_sum_Icc_le_linBound {L R : ℕ} (hLR : L ≤ R) (γ : ℝ) (u : ℕ) :
    ‖∑ r ∈ Finset.Icc 1 L, e (((u : ℝ) * γ) * (r : ℝ))‖ ≤ linBound R γ u := by
  have hrew : ∑ r ∈ Finset.Icc 1 L, e (((u : ℝ) * γ) * (r : ℝ)) =
      ∑ r ∈ Finset.Icc 1 L, e ((r : ℝ) * ((u : ℝ) * γ)) :=
    Finset.sum_congr rfl fun r _ => by congr 1; ring
  rw [hrew]
  have hcard : ‖∑ r ∈ Finset.Icc 1 L, e ((r : ℝ) * ((u : ℝ) * γ))‖ ≤ (R : ℝ) :=
    (norm_sum_Icc_one_e_le_card L _).trans (by exact_mod_cast hLR)
  unfold linBound
  split_ifs with hz
  · exact hcard
  · have hpos : 0 < |(u : ℝ) * γ - round ((u : ℝ) * γ)| :=
      lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)
    exact le_min hcard (norm_sum_Icc_one_e_le L hpos)

private lemma sum_linBound_le (U R q : ℕ) (hq : 1 ≤ q) (a : ℤ)
    (hcop : Nat.Coprime a.natAbs q) (γ : ℝ)
    (happrox : ∀ u, 1 ≤ u → u ≤ U →
      |(u : ℝ) * γ - ((u : ℤ) * a : ℝ) / (q : ℝ)| ≤ (2 * (q : ℝ))⁻¹) :
    ∑ u ∈ Finset.Icc 1 U, linBound R γ u ≤
      ((U : ℝ) / (q : ℝ) + 1) * ((R : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  let f : ℕ → ℝ := fun u => if 1 ≤ u ∧ u ≤ U then linBound R γ u else 0
  have hf_nonneg : ∀ u, 0 ≤ f u := fun u => by
    dsimp only [f]
    split_ifs
    · exact linBound_nonneg R γ u
    · exact le_rfl
  have hf_eq : ∑ u ∈ Finset.Icc 1 U, linBound R γ u = ∑ u ∈ Finset.Icc 1 U, f u := by
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Finset.mem_Icc] at hu
    simp only [f, hu, and_self, ite_true]
  rw [hf_eq]
  let J : ℕ := U / q + 1
  have hblock_cover :
      ∑ u ∈ Finset.Icc 1 U, f u ≤
        ∑ j ∈ Finset.range J, ∑ t ∈ Finset.range q, f (j * q + t) := by
    rw [← Finset.sum_product']
    have hinj : Set.InjOn (fun u : ℕ => (u / q, u % q)) (Finset.Icc 1 U : Set ℕ) := by
      intro u₁ _ u₂ _ heq
      have hd : u₁ / q = u₂ / q := congrArg Prod.fst heq
      have hm : u₁ % q = u₂ % q := congrArg Prod.snd heq
      have e1 := Nat.div_add_mod u₁ q
      have e2 := Nat.div_add_mod u₂ q
      rw [hd, hm] at e1
      linarith
    have hmaps : Finset.image (fun u : ℕ => (u / q, u % q)) (Finset.Icc 1 U) ⊆
        Finset.range J ×ˢ Finset.range q := by
      intro p hp
      rcases Finset.mem_image.1 hp with ⟨u, hu, rfl⟩
      simp only [Finset.mem_Icc] at hu
      simp only [Finset.mem_product, Finset.mem_range, J]
      exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hu.2), Nat.mod_lt u hq0⟩
    have hrew : ∑ u ∈ Finset.Icc 1 U, f u =
        ∑ p ∈ Finset.image (fun u : ℕ => (u / q, u % q)) (Finset.Icc 1 U),
          f (p.1 * q + p.2) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      have := Nat.div_add_mod u q
      linarith
    rw [hrew]
    exact Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => hf_nonneg _
  let g : ℕ → ℝ := fun v =>
    if v = 0 then (R : ℝ) else (q : ℝ) / (v : ℝ) + (q : ℝ) / ((q - v : ℕ) : ℝ)
  have hg_nonneg : ∀ v, 0 ≤ g v := fun v => by
    dsimp only [g]
    split_ifs <;> positivity
  have hblock_bound : ∀ j : ℕ,
      ∑ t ∈ Finset.range q, f (j * q + t) ≤ (R : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    intro j
    let φ : ℕ → ℕ := fun t => ((((j * q + t : ℕ) : ℤ) * a) % (q : ℤ)).toNat
    have hφ_lt : ∀ t, φ t < q := fun t => by
      dsimp only [φ]
      have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq0
      have h1 := Int.emod_lt_of_pos ((((j * q + t : ℕ) : ℤ) * a)) hqZ
      have h2 := Int.emod_nonneg ((((j * q + t : ℕ) : ℤ) * a)) hqZ.ne'
      omega
    have hφ_inj : Set.InjOn φ (Finset.range q : Set ℕ) := by
      intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
      have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq0
      have hr1 := Int.emod_nonneg ((((j * q + t₁ : ℕ) : ℤ) * a)) hqZ.ne'
      have hr2 := Int.emod_nonneg ((((j * q + t₂ : ℕ) : ℤ) * a)) hqZ.ne'
      have hmod_eq : ((((j * q + t₁ : ℕ) : ℤ) * a) % (q : ℤ)) =
          ((((j * q + t₂ : ℕ) : ℤ) * a) % (q : ℤ)) := by
        have h1 : (φ t₁ : ℤ) = ((((j * q + t₁ : ℕ) : ℤ) * a) % (q : ℤ)) :=
          Int.toNat_of_nonneg hr1
        have h2 : (φ t₂ : ℤ) = ((((j * q + t₂ : ℕ) : ℤ) * a) % (q : ℤ)) :=
          Int.toNat_of_nonneg hr2
        rw [← h1, ← h2, heq]
      have hdvd : (q : ℤ) ∣ (((j * q + t₁ : ℕ) : ℤ) * a - ((j * q + t₂ : ℕ) : ℤ) * a) := by
        have e1 := Int.mul_ediv_add_emod (((j * q + t₁ : ℕ) : ℤ) * a) (q : ℤ)
        have e2 := Int.mul_ediv_add_emod (((j * q + t₂ : ℕ) : ℤ) * a) (q : ℤ)
        refine ⟨(((j * q + t₁ : ℕ) : ℤ) * a) / (q : ℤ) -
          (((j * q + t₂ : ℕ) : ℤ) * a) / (q : ℤ), ?_⟩
        linarith
      have hdvd' : (q : ℤ) ∣ ((t₁ : ℤ) - (t₂ : ℤ)) * a := by
        convert hdvd using 1
        push_cast
        ring
      have hdvd_nat : q ∣ (((t₁ : ℤ) - (t₂ : ℤ)).natAbs * a.natAbs) := by
        have h1 : ((q : ℤ).natAbs) ∣ (((t₁ : ℤ) - (t₂ : ℤ)) * a).natAbs :=
          Int.natAbs_dvd_natAbs.2 hdvd'
        simpa [Int.natAbs_mul] using h1
      have hdvd_diff : q ∣ ((t₁ : ℤ) - (t₂ : ℤ)).natAbs :=
        hcop.symm.dvd_of_dvd_mul_right hdvd_nat
      have hlt_diff : ((t₁ : ℤ) - (t₂ : ℤ)).natAbs < q := by omega
      have hzero : ((t₁ : ℤ) - (t₂ : ℤ)).natAbs = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt_diff
      omega
    have hfg : ∀ t ∈ Finset.range q, f (j * q + t) ≤ g (φ t) := by
      intro t _
      set h := j * q + t
      dsimp only [f]
      split_ifs with hh
      · rcases Nat.eq_zero_or_pos (φ t) with hv0 | hvpos
        · simp only [g, hv0, ite_true]
          unfold linBound
          split_ifs
          · exact le_rfl
          · exact min_le_left _ _
        · have hv_lt : φ t < q := hφ_lt t
          set v := φ t
          set u := min v (q - v)
          have hu_pos : 1 ≤ u := by simp only [u]; omega
          have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
          have hround_lb : (u : ℝ) / (2 * (q : ℝ)) ≤ |(h : ℝ) * γ - round ((h : ℝ) * γ)| := by
            set z : ℤ := round ((h : ℝ) * γ)
            have h1 := abs_int_sub_mul_ge_min_emod ((h : ℤ) * a) hq0 z
            have h2 : (u : ℝ) / (q : ℝ) ≤ |((h : ℤ) * a : ℝ) / (q : ℝ) - (z : ℝ)| := by
              rw [div_le_iff₀ hqR]
              have heq : |((h : ℤ) * a : ℝ) / (q : ℝ) - (z : ℝ)| * (q : ℝ) =
                  |(((h : ℤ) * a : ℤ) : ℝ) - (z : ℝ) * (q : ℝ)| := by
                have hqabs : |(q : ℝ)| = (q : ℝ) := abs_of_pos hqR
                calc |((h : ℤ) * a : ℝ) / (q : ℝ) - (z : ℝ)| * (q : ℝ)
                    = |((h : ℤ) * a : ℝ) / (q : ℝ) - (z : ℝ)| * |(q : ℝ)| := by rw [hqabs]
                  _ = |(((h : ℤ) * a : ℝ) / (q : ℝ) - (z : ℝ)) * (q : ℝ)| := (abs_mul _ _).symm
                  _ = |(((h : ℤ) * a : ℤ) : ℝ) - (z : ℝ) * (q : ℝ)| := by
                      congr 1
                      have hqne : (q : ℝ) ≠ 0 := hqR.ne'
                      push_cast
                      field_simp
              rw [heq]
              exact h1
            have h3 := happrox h hh.1 hh.2
            have htri : |((h : ℤ) * a : ℝ) / (q : ℝ) - (z : ℝ)| ≤
                |(h : ℝ) * γ - (z : ℝ)| + |(h : ℝ) * γ - ((h : ℤ) * a : ℝ) / (q : ℝ)| := by
              have hle := abs_sub_le (((h : ℤ) * a : ℝ) / (q : ℝ)) ((h : ℝ) * γ) (z : ℝ)
              rw [abs_sub_comm (((h : ℤ) * a : ℝ) / (q : ℝ)) ((h : ℝ) * γ)] at hle
              linarith
            have h4 : (u : ℝ) / (q : ℝ) - (2 * (q : ℝ))⁻¹ ≤ |(h : ℝ) * γ - (z : ℝ)| := by
              linarith
            have h5 : (u : ℝ) / (2 * (q : ℝ)) ≤ (u : ℝ) / (q : ℝ) - (2 * (q : ℝ))⁻¹ := by
              rw [sub_eq_add_neg, div_eq_mul_inv, div_eq_mul_inv]
              have hq_inv_pos : 0 < ((q : ℝ))⁻¹ := inv_pos.2 hqR
              have : (2 * (q : ℝ))⁻¹ = (2 : ℝ)⁻¹ * ((q : ℝ))⁻¹ := by rw [mul_inv]
              rw [this]
              nlinarith
            exact h5.trans h4
          have hdist_pos : 0 < |(h : ℝ) * γ - round ((h : ℝ) * γ)| := by
            have : (0 : ℝ) < (u : ℝ) / (2 * (q : ℝ)) := by positivity
            linarith
          have hlb_le : linBound R γ h ≤ (q : ℝ) / (u : ℝ) := by
            unfold linBound
            rw [if_neg hdist_pos.ne']
            refine (min_le_right _ _).trans ?_
            calc (2 * |(h : ℝ) * γ - round ((h : ℝ) * γ)|)⁻¹
                ≤ (2 * ((u : ℝ) / (2 * (q : ℝ))))⁻¹ := inv_anti₀ (by positivity) (by linarith)
              _ = (q : ℝ) / (u : ℝ) := by field_simp
          have hu_le : (q : ℝ) / (u : ℝ) ≤ g v := by
            have hv_ne : v ≠ 0 := hvpos.ne'
            simp only [g, hv_ne, ite_false]
            rcases le_total v (q - v) with hle | hle
            · rw [show u = v from Nat.min_eq_left hle]
              linarith [show (0 : ℝ) ≤ (q : ℝ) / ((q - v : ℕ) : ℝ) by positivity]
            · rw [show u = q - v from Nat.min_eq_right hle]
              linarith [show (0 : ℝ) ≤ (q : ℝ) / (v : ℝ) by positivity]
          exact hlb_le.trans hu_le
      · exact hg_nonneg _
    have hsum_g : ∑ t ∈ Finset.range q, f (j * q + t) ≤ ∑ v ∈ Finset.range q, g v := by
      calc ∑ t ∈ Finset.range q, f (j * q + t)
          ≤ ∑ t ∈ Finset.range q, g (φ t) := Finset.sum_le_sum hfg
        _ = ∑ v ∈ (Finset.range q).image φ, g v := (Finset.sum_image hφ_inj).symm
        _ ≤ ∑ v ∈ Finset.range q, g v := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hg_nonneg _
            intro v hv
            rcases Finset.mem_image.1 hv with ⟨t, _, rfl⟩
            exact Finset.mem_range.2 (hφ_lt t)
    have hsplit : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hval : ∑ v ∈ Finset.range q, g v =
        (R : ℝ) + 2 * (q : ℝ) * ∑ v ∈ Finset.Ico 1 q, ((v : ℝ))⁻¹ := by
      rw [hsplit, Finset.sum_insert (by simp)]
      have hg0 : g 0 = (R : ℝ) := by simp [g]
      rw [hg0]
      congr 1
      have hbody : ∑ v ∈ Finset.Ico 1 q, g v =
          ∑ v ∈ Finset.Ico 1 q, (q : ℝ) / (v : ℝ) +
          ∑ v ∈ Finset.Ico 1 q, (q : ℝ) / ((q - v : ℕ) : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hv => ?_
        simp only [Finset.mem_Ico] at hv
        have hv0 : v ≠ 0 := by omega
        simp only [g, hv0, ite_false]
      rw [hbody]
      have hrev : ∑ v ∈ Finset.Ico 1 q, (q : ℝ) / ((q - v : ℕ) : ℝ) =
          ∑ v ∈ Finset.Ico 1 q, (q : ℝ) / (v : ℝ) := by
        refine Finset.sum_nbij (fun v => q - v) ?_ ?_ ?_ ?_
        · intro v hv; simp only [Finset.mem_Ico] at hv ⊢; omega
        · intro v₁ hv₁ v₂ hv₂ h
          simp only [Finset.mem_coe, Finset.mem_Ico] at hv₁ hv₂
          dsimp only at h
          omega
        · intro w hw
          simp only [Finset.mem_coe, Finset.mem_Ico] at hw
          refine ⟨q - w, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, ?_⟩
          dsimp only
          omega
        · intro v _; rfl
      have hdiv : ∑ v ∈ Finset.Ico 1 q, (q : ℝ) / (v : ℝ) =
          (q : ℝ) * ∑ v ∈ Finset.Ico 1 q, ((v : ℝ))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => div_eq_mul_inv _ _
      rw [hrev, ← two_mul, hdiv]
      ring
    have hharm := sum_inv_Ico_le_one_add_log q hq
    calc ∑ t ∈ Finset.range q, f (j * q + t)
        ≤ ∑ v ∈ Finset.range q, g v := hsum_g
      _ = (R : ℝ) + 2 * (q : ℝ) * ∑ v ∈ Finset.Ico 1 q, ((v : ℝ))⁻¹ := hval
      _ ≤ (R : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by gcongr
  have hJ_le : (J : ℝ) ≤ (U : ℝ) / (q : ℝ) + 1 := by
    simp only [J]
    push_cast
    have hdiv : ((U / q : ℕ) : ℝ) ≤ (U : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hqR]
      exact_mod_cast Nat.div_mul_le_self U q
    linarith
  have hlog_nn : 0 ≤ 1 + Real.log (q : ℝ) := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith [Real.log_nonneg h1]
  calc ∑ u ∈ Finset.Icc 1 U, f u
      ≤ ∑ j ∈ Finset.range J, ∑ t ∈ Finset.range q, f (j * q + t) := hblock_cover
    _ ≤ ∑ _j ∈ Finset.range J, ((R : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        Finset.sum_le_sum fun j _ => hblock_bound j
    _ = (J : ℝ) * ((R : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by simp; ring
    _ ≤ ((U : ℝ) / (q : ℝ) + 1) * ((R : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
        gcongr

/- ### Section 6: Elementary exponent inequalities for D ≥ 3 -/

private lemma two_mul_sq_le_two_pow_two_mul (D : ℕ) (hD : 3 ≤ D) :
    2 * D ^ 2 ≤ 2 ^ (2 * D) := by
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ D hD ih =>
    have hstep : 2 * (D + 1) ^ 2 ≤ 4 * (2 * D ^ 2) := by nlinarith
    have hpow : 2 ^ (2 * (D + 1)) = 4 * 2 ^ (2 * D) := by
      rw [show 2 * (D + 1) = 2 * D + 2 by omega, pow_add]; ring
    rw [hpow]
    exact hstep.trans (Nat.mul_le_mul_left 4 ih)

private lemma eight_mul_sq_le_two_pow (D : ℕ) (hD : 3 ≤ D) :
    8 * D ^ 2 ≤ 2 ^ (2 * D + 1) := by
  have h1 := two_mul_sq_le_two_pow_two_mul D hD
  have h2 : 8 * D ^ 2 = 4 * (2 * D ^ 2) := by ring
  have h3 : 2 ^ (2 * D + 1) = 2 * 2 ^ (2 * D) := by rw [pow_succ, mul_comm]
  -- Check stronger directly by induction on D ≥ 3
  clear h1 h2 h3
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ D hD ih =>
    have hstep : 8 * (D + 1) ^ 2 ≤ 4 * (8 * D ^ 2) := by nlinarith
    have hpow : 2 ^ (2 * (D + 1) + 1) = 4 * 2 ^ (2 * D + 1) := by
      rw [show 2 * (D + 1) + 1 = (2 * D + 1) + 2 by omega, pow_add]; ring
    rw [hpow]
    exact hstep.trans (Nat.mul_le_mul_left 4 ih)

private lemma poly_le_two_pow_add_two (D : ℕ) (hD : 3 ≤ D) :
    2 * D ^ 2 + 2 * D + 1 ≤ 2 ^ (D + 2) := by
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ D hD ih =>
    have hstep : 2 * (D + 1) ^ 2 + 2 * (D + 1) + 1 ≤ 2 * (2 * D ^ 2 + 2 * D + 1) := by
      nlinarith
    have hpow : 2 ^ (D + 1 + 2) = 2 * 2 ^ (D + 2) := by
      rw [show D + 1 + 2 = (D + 2) + 1 by omega, pow_succ, mul_comm]
    rw [hpow]
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

private lemma exp_R_le_target (D : ℕ) (hD : 3 ≤ D) :
    8 * D ^ 2 * 2 ^ (2 * D ^ 2) ≤ 2 ^ (2 ^ (D + 2)) := by
  calc 8 * D ^ 2 * 2 ^ (2 * D ^ 2)
      ≤ 2 ^ (2 * D + 1) * 2 ^ (2 * D ^ 2) :=
        Nat.mul_le_mul_right _ (eight_mul_sq_le_two_pow D hD)
    _ = 2 ^ (2 * D ^ 2 + 2 * D + 1) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ (2 ^ (D + 2)) := Nat.pow_le_pow_right (by norm_num) (poly_le_two_pow_add_two D hD)

private lemma factorial_le_pow_self (D : ℕ) : D.factorial ≤ D ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Nat.factorial_succ, pow_succ']
    have h1 : D ^ D ≤ (D + 1) ^ D := Nat.pow_le_pow_left (Nat.le_succ D) D
    exact Nat.mul_le_mul_left (D + 1) (ih.trans h1)

private lemma rhs_exp_lt_lhs_exp (D : ℕ) (hD : 3 ≤ D) :
    3 * 2 ^ D + 2 * D ^ 2 + 3 * D + 10 + 2 * D * (D - 2) * 2 ^ (2 * D ^ 2) <
      4 * D ^ 2 * 2 ^ (2 * D ^ 2) := by
  have hD2 : 2 * D * (D - 2) ≤ 2 * D ^ 2 := by
    have : D - 2 ≤ D := Nat.sub_le D 2
    nlinarith
  have h1 : 3 * 2 ^ D ≤ 2 ^ (2 * D ^ 2) := by
    have hexp : D + 2 ≤ 2 * D ^ 2 := by nlinarith
    calc 3 * 2 ^ D ≤ 4 * 2 ^ D := by omega
      _ = 2 ^ (D + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ (2 * D ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp
  have h2 : 2 * D ^ 2 + 3 * D + 10 < 2 ^ (2 * D ^ 2) := by
    have hlt := Nat.lt_two_pow_self (n := 2 * D ^ 2)
    have hbig : 2 * D ^ 2 + 3 * D + 10 < 2 ^ (2 * D ^ 2) := by
      have hsub : 2 * D ^ 2 + 3 * D + 10 ≤ 6 * D ^ 2 := by nlinarith
      have h6 : 6 * D ^ 2 < 2 ^ (2 * D ^ 2) := by
        have h3 : 2 * D + 1 ≤ 2 * D ^ 2 := by nlinarith
        have h4 : 8 * D ^ 2 ≤ 2 ^ (2 * D + 1) := eight_mul_sq_le_two_pow D hD
        have h5 : 2 ^ (2 * D + 1) ≤ 2 ^ (2 * D ^ 2) := Nat.pow_le_pow_right (by norm_num) h3
        nlinarith
      omega
    exact hbig
  have hA : 2 * D * (D - 2) * 2 ^ (2 * D ^ 2) ≤ 2 * D ^ 2 * 2 ^ (2 * D ^ 2) :=
    Nat.mul_le_mul_right _ hD2
  have hB : 2 * 2 ^ (2 * D ^ 2) ≤ 2 * D ^ 2 * 2 ^ (2 * D ^ 2) := by
    have : 2 ≤ 2 * D ^ 2 := by nlinarith
    exact Nat.mul_le_mul_right _ this
  nlinarith

private lemma prod_div_add_one_eq (U R q L : ℝ) (hq : q ≠ 0) :
    (U / q + 1) * (R + 2 * q * L) = U * R / q + R + 2 * U * L + 2 * q * L := by
  field_simp
  ring

private lemma danicic_log_X_le (D Q S X : ℕ) (hD : 3 ≤ D) (hQ : 2 ≤ Q) (hS : 1 ≤ S)
    (hX : X = 2 * D.factorial * Q ^ 2 * (S ^ (2 * D ^ 2)) ^ (D - 1)) :
    1 + Real.log (X : ℝ) ≤ 4 * (D.factorial : ℝ) * (D : ℝ) ^ 3 * (Q : ℝ) * (S : ℝ) := by
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQpos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hfac_pos : (0 : ℝ) < (D.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos D
  have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hXR : (X : ℝ) = (2 * (D.factorial : ℝ)) * ((Q : ℝ) ^ 2) * ((S : ℝ) ^ (2 * D ^ 2 * (D - 1))) := by
    rw [hX, ← pow_mul]
    push_cast
    ring
  have hlog_split : Real.log (X : ℝ) =
      Real.log (2 * (D.factorial : ℝ)) + 2 * Real.log (Q : ℝ) +
      ((2 * D ^ 2 * (D - 1) : ℕ) : ℝ) * Real.log (S : ℝ) := by
    rw [hXR, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hl1 : Real.log (2 * (D.factorial : ℝ)) ≤ 2 * (D.factorial : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (D.factorial : ℝ))]
  have hl2 : Real.log (Q : ℝ) ≤ (Q : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hQpos]
  have hl3 : Real.log (S : ℝ) ≤ (S : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hS_posR]
  have hDR : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hfac1 : (1 : ℝ) ≤ (D.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos D
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hD3_27 : (27 : ℝ) ≤ (D : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hDR 3
    norm_num at this
    exact this
  have hkD : ((2 * D ^ 2 * (D - 1) : ℕ) : ℝ) ≤ 2 * (D : ℝ) ^ 3 := by
    have h1 : 2 * D ^ 2 * (D - 1) ≤ 2 * D ^ 3 := by
      have : D - 1 ≤ D := Nat.sub_le D 1
      have : 2 * D ^ 2 * (D - 1) ≤ 2 * D ^ 2 * D := Nat.mul_le_mul_left _ this
      have hcube : 2 * D ^ 2 * D = 2 * D ^ 3 := by ring
      omega
    exact_mod_cast h1
  have hprod_ge : (1 : ℝ) ≤ (D.factorial : ℝ) * (D : ℝ) ^ 3 * (Q : ℝ) * (S : ℝ) := by
    have h1 : (1 : ℝ) ≤ (D.factorial : ℝ) * (D : ℝ) ^ 3 := by nlinarith
    have h2 : (1 : ℝ) ≤ (Q : ℝ) * (S : ℝ) := by nlinarith
    nlinarith
  have hterm_a : 2 * (D.factorial : ℝ) ≤ (D.factorial : ℝ) * (D : ℝ) ^ 3 * (Q : ℝ) * (S : ℝ) := by
    have h1 : (54 : ℝ) ≤ (D : ℝ) ^ 3 * (Q : ℝ) := by nlinarith
    have h2 : (2 : ℝ) ≤ (D : ℝ) ^ 3 * (Q : ℝ) * (S : ℝ) := by nlinarith
    nlinarith
  have hterm_b : 2 * (Q : ℝ) ≤ (D.factorial : ℝ) * (D : ℝ) ^ 3 * (Q : ℝ) * (S : ℝ) := by
    have h1 : (27 : ℝ) ≤ (D.factorial : ℝ) * (D : ℝ) ^ 3 := by nlinarith
    have h2 : (2 : ℝ) ≤ (D.factorial : ℝ) * (D : ℝ) ^ 3 * (S : ℝ) := by nlinarith
    nlinarith
  have hterm_c : ((2 * D ^ 2 * (D - 1) : ℕ) : ℝ) * Real.log (S : ℝ) ≤
      (D.factorial : ℝ) * (D : ℝ) ^ 3 * (Q : ℝ) * (S : ℝ) := by
    have h1 : ((2 * D ^ 2 * (D - 1) : ℕ) : ℝ) * Real.log (S : ℝ) ≤ (2 * (D : ℝ) ^ 3) * (S : ℝ) :=
      mul_le_mul hkD hl3 (Real.log_nonneg hS1) (by positivity)
    have h2 : (2 : ℝ) ≤ (D.factorial : ℝ) * (Q : ℝ) := by nlinarith
    have h3 : (2 : ℝ) * ((D : ℝ) ^ 3 * (S : ℝ)) ≤
        ((D.factorial : ℝ) * (Q : ℝ)) * ((D : ℝ) ^ 3 * (S : ℝ)) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  rw [hlog_split]
  linarith

private lemma danicic_lin_bound (D Q S R U X qm : ℕ) (hD : 3 ≤ D) (hQ : 2 ≤ Q)
    (hS : 1 ≤ S) (hR : 1 ≤ R) (hqm : 1 ≤ qm)
    (hU : U = R ^ (D - 1))
    (hX : X = 2 * D.factorial * Q ^ 2 * U)
    (hX_S : X = 2 * D.factorial * Q ^ 2 * (S ^ (2 * D ^ 2)) ^ (D - 1))
    (hqm_lb : (R : ℝ) ≤ (D.factorial : ℝ) * (Q : ℝ) ^ 3 * (qm : ℝ))
    (hqm_ub : (qm : ℝ) ≤ (X : ℝ)) :
    ((U : ℝ) / (qm : ℝ) + 1) * ((R : ℝ) + 2 * (qm : ℝ) * (1 + Real.log (qm : ℝ))) ≤
      32 * (D.factorial : ℝ) ^ 2 * (D : ℝ) ^ 3 * (Q : ℝ) ^ 4 * (S : ℝ) * (U : ℝ) := by
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hqm_posR : (0 : ℝ) < (qm : ℝ) := by exact_mod_cast hqm
  have hqm_ne : (qm : ℝ) ≠ 0 := hqm_posR.ne'
  have hX_pos : 1 ≤ X := by
    have h1 : 1 ≤ D.factorial := Nat.factorial_pos D
    have h2 : 1 ≤ Q ^ 2 := Nat.one_le_pow 2 Q (by omega)
    have h3 : 1 ≤ U := by rw [hU]; exact Nat.one_le_pow _ _ hR
    rw [hX]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) h1) h2) h3
  have hlog_qm : 1 + Real.log (qm : ℝ) ≤ 1 + Real.log (X : ℝ) := by
    linarith [Real.log_le_log hqm_posR hqm_ub]
  have hlogX_le := danicic_log_X_le D Q S X hD hQ hS hX_S
  have hexp := prod_div_add_one_eq (U : ℝ) (R : ℝ) (qm : ℝ) (1 + Real.log (qm : ℝ)) hqm_ne
  have hlogX_ge1 : (1 : ℝ) ≤ 1 + Real.log (X : ℝ) := by
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_pos
    linarith [Real.log_nonneg hX1]
  have hUR : (U : ℝ) * (R : ℝ) / (qm : ℝ) ≤ (D.factorial : ℝ) * (Q : ℝ) ^ 3 * (U : ℝ) := by
    rw [div_le_iff₀ hqm_posR]
    have h1 := mul_le_mul_of_nonneg_left hqm_lb (by positivity : (0 : ℝ) ≤ (U : ℝ))
    linarith
  have hR_le_U : (R : ℝ) ≤ (U : ℝ) := by
    have : R ^ 1 ≤ R ^ (D - 1) := Nat.pow_le_pow_right hR (by omega)
    rw [pow_one, ← hU] at this
    exact_mod_cast this
  have hX_val : (X : ℝ) = 2 * (D.factorial : ℝ) * (Q : ℝ) ^ 2 * (U : ℝ) := by
    rw [hX]; push_cast; ring
  have hDQ3 : (1 : ℝ) ≤ (D.factorial : ℝ) * (Q : ℝ) ^ 3 := by
    have h1 : (1 : ℝ) ≤ (D.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos D
    have h2 : (1 : ℝ) ≤ (Q : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hterm1 : (U : ℝ) * (R : ℝ) / (qm : ℝ) ≤
      (D.factorial : ℝ) * (Q : ℝ) ^ 3 * (1 + Real.log (X : ℝ)) * (U : ℝ) := by
    calc (U : ℝ) * (R : ℝ) / (qm : ℝ)
        ≤ (D.factorial : ℝ) * (Q : ℝ) ^ 3 * (U : ℝ) := hUR
      _ ≤ (D.factorial : ℝ) * (Q : ℝ) ^ 3 * (U : ℝ) * (1 + Real.log (X : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hlogX_ge1
      _ = (D.factorial : ℝ) * (Q : ℝ) ^ 3 * (1 + Real.log (X : ℝ)) * (U : ℝ) := by ring
  have hterm2 : (R : ℝ) ≤ (D.factorial : ℝ) * (Q : ℝ) ^ 3 * (1 + Real.log (X : ℝ)) * (U : ℝ) := by
    have hprod : (1 : ℝ) ≤ (D.factorial : ℝ) * (Q : ℝ) ^ 3 * (1 + Real.log (X : ℝ)) := by nlinarith
    calc (R : ℝ) ≤ (U : ℝ) := hR_le_U
      _ ≤ ((D.factorial : ℝ) * (Q : ℝ) ^ 3 * (1 + Real.log (X : ℝ))) * (U : ℝ) :=
          le_mul_of_one_le_left (by positivity) hprod
  have hterm3 : 2 * (U : ℝ) * (1 + Real.log (qm : ℝ)) ≤
      2 * (D.factorial : ℝ) * (Q : ℝ) ^ 3 * (1 + Real.log (X : ℝ)) * (U : ℝ) := by
    have h2 : 2 * (U : ℝ) * (1 + Real.log (qm : ℝ)) ≤
        2 * (U : ℝ) * (1 + Real.log (X : ℝ)) := by gcongr
    have h3 : 2 * (U : ℝ) * (1 + Real.log (X : ℝ)) ≤
        ((D.factorial : ℝ) * (Q : ℝ) ^ 3) * (2 * (U : ℝ) * (1 + Real.log (X : ℝ))) :=
      le_mul_of_one_le_left (by positivity) hDQ3
    linarith
  have hterm4 : 2 * (qm : ℝ) * (1 + Real.log (qm : ℝ)) ≤
      4 * (D.factorial : ℝ) * (Q : ℝ) ^ 3 * (1 + Real.log (X : ℝ)) * (U : ℝ) := by
    have hqm_nn : 0 ≤ 1 + Real.log (qm : ℝ) := by
      have : (1 : ℝ) ≤ (qm : ℝ) := by exact_mod_cast hqm
      linarith [Real.log_nonneg this]
    have h1 : 2 * (qm : ℝ) * (1 + Real.log (qm : ℝ)) ≤ 2 * (X : ℝ) * (1 + Real.log (X : ℝ)) := by
      have hmul := mul_le_mul hqm_ub hlog_qm hqm_nn (by positivity)
      linarith
    have h2 : 2 * (X : ℝ) ≤ 4 * (D.factorial : ℝ) * (Q : ℝ) ^ 3 * (U : ℝ) := by
      rw [hX_val]
      have hQ23 : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 3 := by nlinarith
      have : 4 * (D.factorial : ℝ) * (Q : ℝ) ^ 2 * (U : ℝ) ≤
          4 * (D.factorial : ℝ) * (Q : ℝ) ^ 3 * (U : ℝ) := by gcongr
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 1 + Real.log (X : ℝ))
    linarith
  have hsum8 : ((U : ℝ) / (qm : ℝ) + 1) * ((R : ℝ) + 2 * (qm : ℝ) * (1 + Real.log (qm : ℝ))) ≤
      8 * (D.factorial : ℝ) * (Q : ℝ) ^ 3 * (1 + Real.log (X : ℝ)) * (U : ℝ) := by
    linarith
  calc ((U : ℝ) / (qm : ℝ) + 1) * ((R : ℝ) + 2 * (qm : ℝ) * (1 + Real.log (qm : ℝ)))
      ≤ 8 * (D.factorial : ℝ) * (Q : ℝ) ^ 3 * (1 + Real.log (X : ℝ)) * (U : ℝ) := hsum8
    _ ≤ 8 * (D.factorial : ℝ) * (Q : ℝ) ^ 3 *
          (4 * (D.factorial : ℝ) * (D : ℝ) ^ 3 * (Q : ℝ) * (S : ℝ)) * (U : ℝ) := by gcongr
    _ = 32 * (D.factorial : ℝ) ^ 2 * (D : ℝ) ^ 3 * (Q : ℝ) ^ 4 * (S : ℝ) * (U : ℝ) := by ring

private lemma danicic_final_contradiction (D Q S R U KD : ℕ) (hD : 3 ≤ D) (hQ : 2 ≤ Q)
    (hS : S = Q ^ (4 * 2 ^ (2 * D ^ 2)))
    (hR : R = S ^ (2 * D ^ 2))
    (hU : U = R ^ (D - 1))
    (hKD : KD = ((2 * D ^ 2) ^ (2 ^ (2 * D ^ 2))) ^ (D - 2))
    (hsum_ineq :
      (3 * (R : ℝ) / (8 * (Q : ℝ) ^ 2)) ^ (2 ^ (D - 1)) ≤
        (4 : ℝ) ^ (2 ^ (D - 1) - 1) * (R : ℝ) ^ (2 ^ (D - 1) - 1) +
        (4 : ℝ) ^ (2 ^ (D - 1) - 1) * (R : ℝ) ^ (2 ^ (D - 1) - (D - 1) - 1) *
          ((KD : ℝ) * (S : ℝ) ^ ((D - 1) * (D - 2)) *
            (32 * (D.factorial : ℝ) ^ 2 * (D : ℝ) ^ 3 * (Q : ℝ) ^ 4 * (S : ℝ) * (U : ℝ)))) :
    False := by
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hS_pos : 1 ≤ S := by rw [hS]; exact Nat.one_le_pow _ _ (by omega)
  have hR_pos : 1 ≤ R := by rw [hR]; exact Nat.one_le_pow _ _ hS_pos
  have hD_pow : D ≤ 2 ^ (D - 1) := by
    have h1 : D - 1 < 2 ^ (D - 1) := Nat.lt_two_pow_self
    omega
  have hUR_pow : (R : ℝ) ^ (2 ^ (D - 1) - (D - 1) - 1) * (U : ℝ) = (R : ℝ) ^ (2 ^ (D - 1) - 1) := by
    have hUeq : (U : ℝ) = (R : ℝ) ^ (D - 1) := by rw [hU]; push_cast; rfl
    rw [hUeq, ← pow_add]
    congr 1
    omega
  have hSD2 : (S : ℝ) ^ ((D - 1) * (D - 2)) * (S : ℝ) ≤ (S : ℝ) ^ (D ^ 2) := by
    rw [← pow_succ]
    have hexp : (D - 1) * (D - 2) + 1 ≤ D ^ 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, D = m + 3 := ⟨D - 3, by omega⟩
      have h1 : m + 3 - 1 = m + 2 := by omega
      have h2 : m + 3 - 2 = m + 1 := by omega
      rw [h1, h2]
      nlinarith
    exact pow_le_pow_right₀ (by exact_mod_cast hS_pos) hexp
  set C : ℝ := 32 * (D.factorial : ℝ) ^ 2 * (D : ℝ) ^ 3 * (Q : ℝ) ^ 4 * (KD : ℝ)
  have hC1 : (1 : ℝ) ≤ C := by
    have h1 : (1 : ℝ) ≤ (D.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos D
    have h2 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
    have h3 : (1 : ℝ) ≤ (KD : ℝ) := by
      have : 1 ≤ KD := by
        rw [hKD]
        exact Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by nlinarith))
      exact_mod_cast this
    have h1' : (1 : ℝ) ≤ (D.factorial : ℝ) ^ 2 := one_le_pow₀ h1
    have h2' : (1 : ℝ) ≤ (D : ℝ) ^ 3 := one_le_pow₀ h2
    have hQ4 : (1 : ℝ) ≤ (Q : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    simp only [C]
    nlinarith [mul_le_mul h1' h2' (by norm_num) (by positivity),
      mul_le_mul hQ4 h3 (by norm_num) (by positivity)]
  have hS_D2_ge1 : (1 : ℝ) ≤ (S : ℝ) ^ (D ^ 2) := one_le_pow₀ (by exact_mod_cast hS_pos)
  have hcomb :
      (3 * (R : ℝ) / (8 * (Q : ℝ) ^ 2)) ^ (2 ^ (D - 1)) ≤
        (4 : ℝ) ^ (2 ^ (D - 1)) * (2 * C * (S : ℝ) ^ (D ^ 2)) * (R : ℝ) ^ (2 ^ (D - 1) - 1) := by
    have hmid :
        (R : ℝ) ^ (2 ^ (D - 1) - (D - 1) - 1) *
          ((KD : ℝ) * (S : ℝ) ^ ((D - 1) * (D - 2)) *
            (32 * (D.factorial : ℝ) ^ 2 * (D : ℝ) ^ 3 * (Q : ℝ) ^ 4 * (S : ℝ) * (U : ℝ))) ≤
          C * (S : ℝ) ^ (D ^ 2) * (R : ℝ) ^ (2 ^ (D - 1) - 1) := by
      calc (R : ℝ) ^ (2 ^ (D - 1) - (D - 1) - 1) *
            ((KD : ℝ) * (S : ℝ) ^ ((D - 1) * (D - 2)) *
              (32 * (D.factorial : ℝ) ^ 2 * (D : ℝ) ^ 3 * (Q : ℝ) ^ 4 * (S : ℝ) * (U : ℝ)))
          = C * ((S : ℝ) ^ ((D - 1) * (D - 2)) * (S : ℝ)) *
              ((R : ℝ) ^ (2 ^ (D - 1) - (D - 1) - 1) * (U : ℝ)) := by simp only [C]; ring
        _ ≤ C * (S : ℝ) ^ (D ^ 2) * (R : ℝ) ^ (2 ^ (D - 1) - 1) := by
            rw [hUR_pow]; gcongr
    have h4le : (4 : ℝ) ^ (2 ^ (D - 1) - 1) ≤ (4 : ℝ) ^ (2 ^ (D - 1)) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ 1)
    have h1leC : (1 : ℝ) ≤ C * (S : ℝ) ^ (D ^ 2) := by nlinarith
    have h2 : 1 + C * (S : ℝ) ^ (D ^ 2) ≤ 2 * C * (S : ℝ) ^ (D ^ 2) := by linarith
    calc (3 * (R : ℝ) / (8 * (Q : ℝ) ^ 2)) ^ (2 ^ (D - 1))
        ≤ (4 : ℝ) ^ (2 ^ (D - 1) - 1) * (R : ℝ) ^ (2 ^ (D - 1) - 1) +
          (4 : ℝ) ^ (2 ^ (D - 1) - 1) *
            ((R : ℝ) ^ (2 ^ (D - 1) - (D - 1) - 1) *
              ((KD : ℝ) * (S : ℝ) ^ ((D - 1) * (D - 2)) *
                (32 * (D.factorial : ℝ) ^ 2 * (D : ℝ) ^ 3 * (Q : ℝ) ^ 4 * (S : ℝ) * (U : ℝ)))) := by
            linarith [hsum_ineq]
      _ ≤ (4 : ℝ) ^ (2 ^ (D - 1) - 1) * (R : ℝ) ^ (2 ^ (D - 1) - 1) +
          (4 : ℝ) ^ (2 ^ (D - 1) - 1) * (C * (S : ℝ) ^ (D ^ 2) * (R : ℝ) ^ (2 ^ (D - 1) - 1)) := by
            gcongr
      _ = (4 : ℝ) ^ (2 ^ (D - 1) - 1) * (1 + C * (S : ℝ) ^ (D ^ 2)) * (R : ℝ) ^ (2 ^ (D - 1) - 1) := by
            ring
      _ ≤ (4 : ℝ) ^ (2 ^ (D - 1)) * (2 * C * (S : ℝ) ^ (D ^ 2)) * (R : ℝ) ^ (2 ^ (D - 1) - 1) := by
            gcongr
  have hR_le : (R : ℝ) ≤
      ((8 * (Q : ℝ) ^ 2 / 3) * 4) ^ (2 ^ (D - 1)) * (2 * C * (S : ℝ) ^ (D ^ 2)) := by
    have hR_split : (R : ℝ) ^ (2 ^ (D - 1)) = (R : ℝ) * (R : ℝ) ^ (2 ^ (D - 1) - 1) := by
      rw [← pow_succ', show 2 ^ (D - 1) - 1 + 1 = 2 ^ (D - 1) by
        have : 1 ≤ 2 ^ (D - 1) := Nat.one_le_two_pow; omega]
    have hLHS_rew : (3 * (R : ℝ) / (8 * (Q : ℝ) ^ 2)) ^ (2 ^ (D - 1)) =
        (3 / (8 * (Q : ℝ) ^ 2)) ^ (2 ^ (D - 1)) * (R : ℝ) * (R : ℝ) ^ (2 ^ (D - 1) - 1) := by
      rw [show 3 * (R : ℝ) / (8 * (Q : ℝ) ^ 2) = (3 / (8 * (Q : ℝ) ^ 2)) * (R : ℝ) by ring,
        mul_pow, hR_split]
      ring
    rw [hLHS_rew] at hcomb
    have hRpow_pos : (0 : ℝ) < (R : ℝ) ^ (2 ^ (D - 1) - 1) := by positivity
    have hcancel : (3 / (8 * (Q : ℝ) ^ 2)) ^ (2 ^ (D - 1)) * (R : ℝ) ≤
        (4 : ℝ) ^ (2 ^ (D - 1)) * (2 * C * (S : ℝ) ^ (D ^ 2)) :=
      le_of_mul_le_mul_right hcomb hRpow_pos
    have hinv : ((8 * (Q : ℝ) ^ 2 / 3) ^ (2 ^ (D - 1))) *
        ((3 / (8 * (Q : ℝ) ^ 2)) ^ (2 ^ (D - 1))) = 1 := by
      rw [← mul_pow]
      have h1 : (8 * (Q : ℝ) ^ 2 / 3) * (3 / (8 * (Q : ℝ) ^ 2)) = 1 := by field_simp
      rw [h1, one_pow]
    have hmul := mul_le_mul_of_nonneg_left hcancel
      (by positivity : (0 : ℝ) ≤ (8 * (Q : ℝ) ^ 2 / 3) ^ (2 ^ (D - 1)))
    calc (R : ℝ) = ((8 * (Q : ℝ) ^ 2 / 3) ^ (2 ^ (D - 1)) *
            (3 / (8 * (Q : ℝ) ^ 2)) ^ (2 ^ (D - 1))) * (R : ℝ) := by rw [hinv, one_mul]
      _ = (8 * (Q : ℝ) ^ 2 / 3) ^ (2 ^ (D - 1)) *
            ((3 / (8 * (Q : ℝ) ^ 2)) ^ (2 ^ (D - 1)) * (R : ℝ)) := by ring
      _ ≤ (8 * (Q : ℝ) ^ 2 / 3) ^ (2 ^ (D - 1)) *
            ((4 : ℝ) ^ (2 ^ (D - 1)) * (2 * C * (S : ℝ) ^ (D ^ 2))) := hmul
      _ = ((8 * (Q : ℝ) ^ 2 / 3) * 4) ^ (2 ^ (D - 1)) * (2 * C * (S : ℝ) ^ (D ^ 2)) := by
            rw [mul_pow]; ring
  have hSD2_le : (S : ℝ) ^ (D ^ 2) ≤
      ((8 * (Q : ℝ) ^ 2 / 3) * 4) ^ (2 ^ (D - 1)) * (2 * C) := by
    have hR_split : (R : ℝ) = (S : ℝ) ^ (D ^ 2) * (S : ℝ) ^ (D ^ 2) := by
      have hnat : R = S ^ (D ^ 2) * S ^ (D ^ 2) := by
        rw [hR, ← pow_add, show D ^ 2 + D ^ 2 = 2 * D ^ 2 by ring]
      exact_mod_cast hnat
    rw [hR_split] at hR_le
    have hSD2_pos : (0 : ℝ) < (S : ℝ) ^ (D ^ 2) := by positivity
    have hR_le' : (S : ℝ) ^ (D ^ 2) * (S : ℝ) ^ (D ^ 2) ≤
        (((8 * (Q : ℝ) ^ 2 / 3) * 4) ^ (2 ^ (D - 1)) * (2 * C)) * (S : ℝ) ^ (D ^ 2) := by
      linarith
    exact le_of_mul_le_mul_right hR_le' hSD2_pos
  have hfac1 : ((8 * (Q : ℝ) ^ 2 / 3) * 4) ^ (2 ^ (D - 1)) ≤ (Q : ℝ) ^ (3 * 2 ^ D) := by
    have hbase : (8 * (Q : ℝ) ^ 2 / 3) * 4 ≤ (Q : ℝ) ^ 6 := by
      have h16 : (16 : ℝ) ≤ (Q : ℝ) ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hQR 4
        norm_num at this; linarith
      have h1 : (8 * (Q : ℝ) ^ 2 / 3) * 4 ≤ 16 * (Q : ℝ) ^ 2 := by nlinarith
      have h2 : 16 * (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 4 * (Q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h16 (by positivity)
      have h3 : (Q : ℝ) ^ 4 * (Q : ℝ) ^ 2 = (Q : ℝ) ^ 6 := by ring
      linarith
    calc ((8 * (Q : ℝ) ^ 2 / 3) * 4) ^ (2 ^ (D - 1))
        ≤ ((Q : ℝ) ^ 6) ^ (2 ^ (D - 1)) := pow_le_pow_left₀ (by positivity) hbase _
      _ = (Q : ℝ) ^ (3 * 2 ^ D) := by
          rw [← pow_mul]
          congr 1
          have : 2 ^ D = 2 * 2 ^ (D - 1) := by
            rw [← pow_succ', show D - 1 + 1 = D by omega]
          omega
  have h64 : (64 : ℝ) ≤ (Q : ℝ) ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hQR 6
    norm_num at this; linarith
  have hD_le_QD : (D : ℝ) ≤ (Q : ℝ) ^ D := by
    have hnat : D ≤ Q ^ D := (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hQ D)
    exact_mod_cast hnat
  have hfac_sq : (D.factorial : ℝ) ^ 2 ≤ (Q : ℝ) ^ (2 * D ^ 2) := by
    have h1 : (D.factorial : ℝ) ≤ (D : ℝ) ^ D := by exact_mod_cast factorial_le_pow_self D
    have h2 : (D : ℝ) ^ D ≤ ((Q : ℝ) ^ D) ^ D := pow_le_pow_left₀ (by positivity) hD_le_QD D
    have h3 : (D.factorial : ℝ) ≤ (Q : ℝ) ^ (D ^ 2) := by
      calc (D.factorial : ℝ) ≤ ((Q : ℝ) ^ D) ^ D := h1.trans h2
        _ = (Q : ℝ) ^ (D ^ 2) := by rw [← pow_mul, sq]
    calc (D.factorial : ℝ) ^ 2 ≤ ((Q : ℝ) ^ (D ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      _ = (Q : ℝ) ^ (2 * D ^ 2) := by rw [← pow_mul, mul_comm]
  have hD3 : (D : ℝ) ^ 3 ≤ (Q : ℝ) ^ (3 * D) := by
    calc (D : ℝ) ^ 3 ≤ ((Q : ℝ) ^ D) ^ 3 := pow_le_pow_left₀ (by positivity) hD_le_QD 3
      _ = (Q : ℝ) ^ (3 * D) := by rw [← pow_mul, mul_comm]
  have hKD_le : (KD : ℝ) ≤ (Q : ℝ) ^ (2 * D * (D - 2) * 2 ^ (2 * D ^ 2)) := by
    have hk_le : 2 * D ^ 2 ≤ Q ^ (2 * D) :=
      (two_mul_sq_le_two_pow_two_mul D hD).trans (Nat.pow_le_pow_left hQ (2 * D))
    have hnat : KD ≤ Q ^ (2 * D * (D - 2) * 2 ^ (2 * D ^ 2)) := by
      calc KD = (2 * D ^ 2) ^ (2 ^ (2 * D ^ 2) * (D - 2)) := by rw [hKD, ← pow_mul]
        _ ≤ (Q ^ (2 * D)) ^ (2 ^ (2 * D ^ 2) * (D - 2)) := Nat.pow_le_pow_left hk_le _
        _ = Q ^ (2 * D * (D - 2) * 2 ^ (2 * D ^ 2)) := by rw [← pow_mul]; congr 1; ring
    exact_mod_cast hnat
  have h2C_le : 2 * C ≤
      (Q : ℝ) ^ (2 * D ^ 2 + 3 * D + 10 + 2 * D * (D - 2) * 2 ^ (2 * D ^ 2)) := by
    calc 2 * C
        = 64 * (D.factorial : ℝ) ^ 2 * (D : ℝ) ^ 3 * (Q : ℝ) ^ 4 * (KD : ℝ) := by
          simp only [C]; ring
      _ ≤ (Q : ℝ) ^ 6 * (Q : ℝ) ^ (2 * D ^ 2) * (Q : ℝ) ^ (3 * D) * (Q : ℝ) ^ 4 *
            (Q : ℝ) ^ (2 * D * (D - 2) * 2 ^ (2 * D ^ 2)) := by gcongr
      _ = (Q : ℝ) ^ (2 * D ^ 2 + 3 * D + 10 + 2 * D * (D - 2) * 2 ^ (2 * D ^ 2)) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
          congr 1
          omega
  have hfinal :
      (Q : ℝ) ^ (4 * D ^ 2 * 2 ^ (2 * D ^ 2)) ≤
        (Q : ℝ) ^ (3 * 2 ^ D + 2 * D ^ 2 + 3 * D + 10 + 2 * D * (D - 2) * 2 ^ (2 * D ^ 2)) := by
    have hLHS_S : (S : ℝ) ^ (D ^ 2) = (Q : ℝ) ^ (4 * D ^ 2 * 2 ^ (2 * D ^ 2)) := by
      have hnat : S ^ (D ^ 2) = Q ^ (4 * D ^ 2 * 2 ^ (2 * D ^ 2)) := by
        rw [hS, ← pow_mul]
        congr 1
        ring
      exact_mod_cast hnat
    rw [← hLHS_S]
    calc (S : ℝ) ^ (D ^ 2)
        ≤ ((8 * (Q : ℝ) ^ 2 / 3) * 4) ^ (2 ^ (D - 1)) * (2 * C) := hSD2_le
      _ ≤ (Q : ℝ) ^ (3 * 2 ^ D) *
            (Q : ℝ) ^ (2 * D ^ 2 + 3 * D + 10 + 2 * D * (D - 2) * 2 ^ (2 * D ^ 2)) := by gcongr
      _ = (Q : ℝ) ^ (3 * 2 ^ D + 2 * D ^ 2 + 3 * D + 10 + 2 * D * (D - 2) * 2 ^ (2 * D ^ 2)) := by
            rw [← pow_add]; congr 1; omega
  have hstrict :
      (Q : ℝ) ^ (3 * 2 ^ D + 2 * D ^ 2 + 3 * D + 10 + 2 * D * (D - 2) * 2 ^ (2 * D ^ 2)) <
        (Q : ℝ) ^ (4 * D ^ 2 * 2 ^ (2 * D ^ 2)) :=
    pow_lt_pow_right₀ (by linarith : (1 : ℝ) < (Q : ℝ)) (rhs_exp_lt_lhs_exp D hD)
  linarith

/- ### Section 7: Main proof for D ≥ 3, Q ≥ 2 -/

private lemma danicic_ge_two (D : ℕ) (hD : 3 ≤ D) (α : ℝ) (Q : ℕ) (hQ : 2 ≤ Q) :
    ∃ (r : ℕ) (n : ℤ), 1 ≤ r ∧ r ≤ Q ^ (8 * D ^ 2 * 2 ^ (2 * D ^ 2)) ∧
      |α * (r : ℝ) ^ D - n| ≤ (Q : ℝ)⁻¹ := by
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQpos : (0 : ℝ) < (Q : ℝ) := by linarith
  set k : ℕ := 2 * D ^ 2
  have hk_pos : 1 ≤ k := by simp only [k]; nlinarith
  set ES : ℕ := 4 * 2 ^ k
  set S : ℕ := Q ^ ES
  set ER : ℕ := 8 * D ^ 2 * 2 ^ (2 * D ^ 2)
  have hER_eq : ER = ES * k := by simp only [ER, ES, k]; ring
  set R : ℕ := Q ^ ER
  have hR_Sk : R = S ^ k := by rw [← pow_mul, ← hER_eq]
  have hER_pos : 1 ≤ ER := by
    have : 1 ≤ 2 ^ (2 * D ^ 2) := Nat.one_le_two_pow
    simp only [ER]
    nlinarith
  have hS_pos : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
  have hR_pos : 1 ≤ R := Nat.one_le_pow _ _ (by omega)
  set M : ℕ := Q ^ 2
  set U : ℕ := R ^ (D - 1)
  set X : ℕ := 2 * D.factorial * M * U
  set Y : ℕ := Q ^ (ER - 1)
  have hQY : Q * Y = R := by
    rw [show R = Q ^ ER from rfl, show Y = Q ^ (ER - 1) from rfl, ← pow_succ',
      show ER - 1 + 1 = ER by omega]
  have hY_le_R : Y ≤ R := Nat.pow_le_pow_right (by omega) (Nat.sub_le ER 1)
  have hX_pos : 0 < X := by
    have hfac : 0 < D.factorial := Nat.factorial_pos D
    have hM : 0 < M := by positivity
    have hU : 0 < U := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    positivity
  obtain ⟨q0, hq0_pos, hq0_le, hq0_approx⟩ :=
    Real.exists_nat_abs_mul_sub_round_le α (n := X) hX_pos
  set a0 : ℤ := round ((q0 : ℝ) * α)
  set g : ℕ := Nat.gcd a0.natAbs q0
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hq0_pos
  set q : ℕ := q0 / g
  have hq_mul : g * q = q0 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hq_mul; omega
  have hg_dvd_a0 : (g : ℤ) ∣ a0 := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
  set a : ℤ := a0 / (g : ℤ)
  have ha_mul : (g : ℤ) * a = a0 := Int.mul_ediv_cancel' hg_dvd_a0
  have ha_natAbs : g * a.natAbs = a0.natAbs := by
    have h1 := congrArg Int.natAbs ha_mul
    simpa [Int.natAbs_mul] using h1
  have hcop_aq : Nat.Coprime a.natAbs q := by
    have h1 := Nat.coprime_div_gcd_div_gcd hg_pos (m := a0.natAbs) (n := q0)
    have h2 : a0.natAbs / g = a.natAbs := by
      rw [← ha_natAbs, Nat.mul_div_cancel_left _ hg_pos]
    rw [h2] at h1
    exact h1
  have hq_le_X : q ≤ X := (Nat.div_le_self q0 g).trans hq0_le
  have hq_approx : |(q : ℝ) * α - (a : ℝ)| ≤ (X : ℝ)⁻¹ := by
    have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX_pos
    have h1 : |(q0 : ℝ) * α - (a0 : ℝ)| ≤ (X : ℝ)⁻¹ :=
      hq0_approx.trans (by rw [one_div]; exact inv_anti₀ hXR (by linarith))
    have hfac : (q0 : ℝ) * α - (a0 : ℝ) = (g : ℝ) * ((q : ℝ) * α - (a : ℝ)) := by
      have hqR' : (q0 : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hq_mul.symm
      have haR' : (a0 : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast ha_mul.symm
      rw [hqR', haR']; ring
    rw [hfac, abs_mul, abs_of_pos (by exact_mod_cast hg_pos : (0 : ℝ) < (g : ℝ))] at h1
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    nlinarith [abs_nonneg ((q : ℝ) * α - (a : ℝ))]
  -- Case 1: small denominator q ≤ Y
  by_cases hqY : q ≤ Y
  · refine ⟨q, a * (q : ℤ) ^ (D - 1), hq_pos, hqY.trans hY_le_R, ?_⟩
    have hqD : (q : ℝ) ^ D = (q : ℝ) ^ (D - 1) * (q : ℝ) := by
      rw [← pow_succ, show D - 1 + 1 = D by omega]
    have heq : α * (q : ℝ) ^ D - ((a * (q : ℤ) ^ (D - 1) : ℤ) : ℝ) =
        (q : ℝ) ^ (D - 1) * ((q : ℝ) * α - (a : ℝ)) := by
      push_cast
      rw [hqD]
      ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (D - 1))]
    have hQYD : Q * Y ^ (D - 1) ≤ X := by
      have h1 : Y ^ (D - 1) ≤ U := Nat.pow_le_pow_left hY_le_R (D - 1)
      have h2 : Q ≤ 2 * D.factorial * M := by
        have hfac : 1 ≤ D.factorial := Nat.factorial_pos D
        have hQM : Q ≤ M := by simp only [M]; nlinarith
        nlinarith
      exact Nat.mul_le_mul h2 h1
    have hq_pow : (q : ℝ) ^ (D - 1) ≤ (Y : ℝ) ^ (D - 1) := by
      exact_mod_cast Nat.pow_le_pow_left hqY (D - 1)
    have hQYD_R : (Q : ℝ) * (Y : ℝ) ^ (D - 1) ≤ (X : ℝ) := by exact_mod_cast hQYD
    have hYX : (Y : ℝ) ^ (D - 1) * (X : ℝ)⁻¹ ≤ (Q : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast hX_pos : (0 : ℝ) < (X : ℝ))]
      rw [← one_div, one_div_mul_eq_div, le_div_iff₀ hQpos]
      linarith
    calc (q : ℝ) ^ (D - 1) * |(q : ℝ) * α - (a : ℝ)|
        ≤ (Y : ℝ) ^ (D - 1) * (X : ℝ)⁻¹ :=
          mul_le_mul hq_pow hq_approx (abs_nonneg _) (by positivity)
      _ ≤ (Q : ℝ)⁻¹ := hYX
  -- Case 2: large denominator Y < q ≤ X
  · push Not at hqY
    by_contra hcontra
    push Not at hcontra
    have hdist_gt : ∀ r ∈ Finset.Icc 1 R,
        (Q : ℝ)⁻¹ < |α * (r : ℝ) ^ D - round (α * (r : ℝ) ^ D)| := by
      intro r hr
      simp only [Finset.mem_Icc] at hr
      exact hcontra r (round (α * (r : ℝ) ^ D)) hr.1 hr.2
    obtain ⟨k0, hk0_mem, hk0_lb⟩ := exists_large_exp_sum D Q R α hQ hR_pos hdist_gt
    simp only [Finset.mem_Ico] at hk0_mem
    have hweyl := weyl_iter_le (D - 1) R hR_pos (fun r => (k0 : ℝ) * α * (r : ℝ) ^ D)
    set m : ℕ := D.factorial * k0
    have hm_pos : 1 ≤ m := Nat.mul_pos (Nat.factorial_pos D) (by omega)
    have hm_lt : m < D.factorial * M := Nat.mul_lt_mul_of_pos_left hk0_mem.2 (Nat.factorial_pos D)
    set d : ℕ := Nat.gcd m q
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right m (by omega)
    set m' : ℕ := m / d
    set qm : ℕ := q / d
    have hm'_mul : d * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m q)
    have hqm_mul : d * qm = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right m q)
    have hqm_pos : 1 ≤ qm := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hqm_mul; omega
    set am : ℤ := (m' : ℤ) * a
    have hcop_am : Nat.Coprime am.natAbs qm := by
      have h1 : Nat.Coprime m' qm := Nat.coprime_div_gcd_div_gcd hd_pos
      have h2 : Nat.Coprime a.natAbs qm :=
        hcop_aq.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m q))
      have h3 : am.natAbs = m' * a.natAbs := by
        simp only [am, Int.natAbs_mul, Int.natAbs_natCast]
      rw [h3]
      exact h1.mul_left h2
    set γ : ℝ := (m : ℝ) * α
    set KD : ℕ := (k ^ (2 ^ k)) ^ (D - 2)
    have hweyl_sum_le :
        ∑ h ∈ Fintype.piFinset (fun _ : Fin (D - 1) => Finset.Ico 1 R),
          ‖∑ r ∈ Finset.Icc 1 (R - ∑ i, h i),
            e (iterDiff h (fun n => (k0 : ℝ) * α * (n : ℝ) ^ D) r)‖ ≤
          (KD : ℝ) * (S : ℝ) ^ ((D - 1) * (D - 2)) * ∑ u ∈ Finset.Icc 1 U, linBound R γ u := by
      set P := Fintype.piFinset (fun _ : Fin (D - 1) => Finset.Ico 1 R)
      have hterm_le : ∀ h ∈ P,
          ‖∑ r ∈ Finset.Icc 1 (R - ∑ i, h i),
            e (iterDiff h (fun n => (k0 : ℝ) * α * (n : ℝ) ^ D) r)‖ ≤
          linBound R γ (∏ i, h i) := by
        intro h _
        rw [iterDiff_monomial_norm_eq D (by omega) ((k0 : ℝ) * α) h (R - ∑ i, h i)]
        have harg : (D.factorial : ℝ) * ((k0 : ℝ) * α) * ∏ i, (h i : ℝ) =
            ((∏ i, h i : ℕ) : ℝ) * γ := by
          simp only [γ, m, Nat.cast_prod, Nat.cast_mul]
          ring
        rw [harg]
        exact norm_sum_Icc_le_linBound (Nat.sub_le R _) γ (∏ i, h i)
      have hmaps : ∀ h ∈ P, (∏ i, h i) ∈ Finset.Icc 1 U := by
        intro h hh
        simp only [P, Fintype.mem_piFinset] at hh
        simp only [Finset.mem_Icc, U]
        constructor
        · exact Finset.one_le_prod' fun i _ => (Finset.mem_Ico.1 (hh i)).1
        · calc ∏ i : Fin (D - 1), h i
              ≤ ∏ _i : Fin (D - 1), R := Finset.prod_le_prod' fun i _ => (Finset.mem_Ico.1 (hh i)).2.le
            _ = R ^ (D - 1) := by simp
      have hfiber_card : ∀ u ∈ Finset.Icc 1 U,
          (P.filter (fun h => ∏ i, h i = u)).card ≤ KD * S ^ ((D - 1) * (D - 2)) := by
        intro u hu
        simp only [Finset.mem_Icc] at hu
        have h1 := card_tuples_prod_eq_le (D - 1) R u (by omega) hu.1
        have h2 := card_divisors_pow_le hk_pos hu.1
        have hU_Sk : U = (S ^ (D - 1)) ^ k := by
          have h1' : U = (S ^ k) ^ (D - 1) := by change R ^ (D - 1) = (S ^ k) ^ (D - 1); rw [hR_Sk]
          rw [h1']
          exact (pow_mul S k (D - 1)).symm.trans (by rw [mul_comm, pow_mul])
        have hu_le : u ≤ (S ^ (D - 1)) ^ k := hu.2.trans_eq hU_Sk
        have htau_pow : u.divisors.card ^ k ≤ (k ^ (2 ^ k) * S ^ (D - 1)) ^ k := by
          rw [mul_pow]
          exact h2.trans (Nat.mul_le_mul_left _ hu_le)
        have htau : u.divisors.card ≤ k ^ (2 ^ k) * S ^ (D - 1) := by
          by_contra hlt
          push Not at hlt
          have hpow_lt := Nat.pow_lt_pow_left hlt (by omega : k ≠ 0)
          omega
        have hD2 : D - 1 - 1 = D - 2 := by omega
        rw [hD2] at h1
        calc (P.filter (fun h => ∏ i, h i = u)).card
            ≤ u.divisors.card ^ (D - 2) := h1
          _ ≤ (k ^ (2 ^ k) * S ^ (D - 1)) ^ (D - 2) := Nat.pow_le_pow_left htau (D - 2)
          _ = KD * S ^ ((D - 1) * (D - 2)) := by
              rw [mul_pow]
              change KD * (S ^ (D - 1)) ^ (D - 2) = KD * S ^ ((D - 1) * (D - 2))
              rw [← pow_mul]
      calc ∑ h ∈ P, ‖∑ r ∈ Finset.Icc 1 (R - ∑ i, h i),
              e (iterDiff h (fun n => (k0 : ℝ) * α * (n : ℝ) ^ D) r)‖
          ≤ ∑ h ∈ P, linBound R γ (∏ i, h i) := Finset.sum_le_sum hterm_le
        _ = ∑ u ∈ Finset.Icc 1 U, ∑ h ∈ P.filter (fun h => ∏ i, h i = u), linBound R γ (∏ i, h i) :=
            (Finset.sum_fiberwise_of_maps_to hmaps _).symm
        _ = ∑ u ∈ Finset.Icc 1 U, ((P.filter (fun h => ∏ i, h i = u)).card : ℝ) * linBound R γ u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have hconst : ∑ h ∈ P.filter (fun h => ∏ i, h i = u), linBound R γ (∏ i, h i) =
                ∑ _h ∈ P.filter (fun h => ∏ i, h i = u), linBound R γ u :=
              Finset.sum_congr rfl fun h hh => by rw [(Finset.mem_filter.1 hh).2]
            rw [hconst, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ Finset.Icc 1 U, ((KD : ℝ) * (S : ℝ) ^ ((D - 1) * (D - 2))) * linBound R γ u := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hc : ((P.filter (fun h => ∏ i, h i = u)).card : ℝ) ≤
                (KD : ℝ) * (S : ℝ) ^ ((D - 1) * (D - 2)) := by
              exact_mod_cast hfiber_card u hu
            exact mul_le_mul_of_nonneg_right hc (linBound_nonneg R γ u)
        _ = (KD : ℝ) * (S : ℝ) ^ ((D - 1) * (D - 2)) * ∑ u ∈ Finset.Icc 1 U, linBound R γ u := by
            rw [← Finset.mul_sum]
    have happrox_m : ∀ u, 1 ≤ u → u ≤ U →
        |(u : ℝ) * γ - ((u : ℤ) * am : ℝ) / (qm : ℝ)| ≤ (2 * (qm : ℝ))⁻¹ := by
      intro u _ huU
      have hqmR : (0 : ℝ) < (qm : ℝ) := by exact_mod_cast hqm_pos
      have hqm_ne : (qm : ℝ) ≠ 0 := hqmR.ne'
      have hfac : (u : ℝ) * γ - ((u : ℤ) * am : ℝ) / (qm : ℝ) =
          ((u : ℝ) * (m' : ℝ) / (qm : ℝ)) * ((q : ℝ) * α - (a : ℝ)) := by
        have hm'R : (d : ℝ) * (m' : ℝ) = (m : ℝ) := by exact_mod_cast hm'_mul
        have hqR' : (d : ℝ) * (qm : ℝ) = (q : ℝ) := by exact_mod_cast hqm_mul
        have hamR : (am : ℝ) = (m' : ℝ) * (a : ℝ) := by simp only [am]; push_cast; ring
        have hm_qm : (m : ℝ) * (qm : ℝ) = (m' : ℝ) * (q : ℝ) := by
          calc (m : ℝ) * (qm : ℝ) = ((d : ℝ) * (m' : ℝ)) * (qm : ℝ) := by rw [hm'R]
            _ = (m' : ℝ) * ((d : ℝ) * (qm : ℝ)) := by ring
            _ = (m' : ℝ) * (q : ℝ) := by rw [hqR']
        have hm_eq : (m : ℝ) = (m' : ℝ) * (q : ℝ) * ((qm : ℝ))⁻¹ := by
          rw [← hm_qm, mul_inv_cancel_right₀ hqm_ne]
        simp only [γ]
        rw [hamR]
        push_cast
        rw [div_eq_mul_inv, div_eq_mul_inv]
        calc (u : ℝ) * ((m : ℝ) * α) - (u : ℝ) * ((m' : ℝ) * (a : ℝ)) * ((qm : ℝ))⁻¹
            = (u : ℝ) * (((m' : ℝ) * (q : ℝ) * ((qm : ℝ))⁻¹) * α) -
                (u : ℝ) * ((m' : ℝ) * (a : ℝ)) * ((qm : ℝ))⁻¹ := by rw [hm_eq]
          _ = (u : ℝ) * (m' : ℝ) * ((qm : ℝ))⁻¹ * ((q : ℝ) * α - (a : ℝ)) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) * (m' : ℝ) / (qm : ℝ))]
      have hm'_le : m' ≤ D.factorial * M := (Nat.div_le_self m d).trans hm_lt.le
      have hum' : (u : ℝ) * (m' : ℝ) ≤ (U : ℝ) * ((D.factorial : ℝ) * (M : ℝ)) := by
        have huR' : (u : ℝ) ≤ (U : ℝ) := by exact_mod_cast huU
        have hm'R' : (m' : ℝ) ≤ (D.factorial : ℝ) * (M : ℝ) := by exact_mod_cast hm'_le
        exact mul_le_mul huR' hm'R' (by positivity) (by positivity)
      have hUMX : (U : ℝ) * ((D.factorial : ℝ) * (M : ℝ)) / (qm : ℝ) * (X : ℝ)⁻¹ =
          (2 * (qm : ℝ))⁻¹ := by
        have hXR : (X : ℝ) = 2 * (D.factorial : ℝ) * (M : ℝ) * (U : ℝ) := by
          simp only [X]; push_cast; ring
        have hfac_ne : (D.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos D).ne'
        have hM_ne : (M : ℝ) ≠ 0 := by positivity
        have hU_ne : (U : ℝ) ≠ 0 := by
          have : 0 < U := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
          exact_mod_cast this.ne'
        rw [hXR]
        field_simp
      calc ((u : ℝ) * (m' : ℝ) / (qm : ℝ)) * |(q : ℝ) * α - (a : ℝ)|
          ≤ ((U : ℝ) * ((D.factorial : ℝ) * (M : ℝ)) / (qm : ℝ)) * (X : ℝ)⁻¹ := by gcongr
        _ = (2 * (qm : ℝ))⁻¹ := hUMX
    have hlin_sum := sum_linBound_le U R qm hqm_pos am hcop_am γ happrox_m
    have hqm_lb : (R : ℝ) ≤ (D.factorial : ℝ) * (Q : ℝ) ^ 3 * (qm : ℝ) := by
      have hd_le : d ≤ D.factorial * M := (Nat.gcd_le_left q (by omega)).trans hm_lt.le
      have h1 : Y ≤ d * qm := by rw [hqm_mul]; exact hqY.le
      have h2 : Q * Y ≤ Q * (D.factorial * M * qm) :=
        Nat.mul_le_mul_left Q (h1.trans (Nat.mul_le_mul_right qm hd_le))
      rw [hQY] at h2
      have h3 : (R : ℝ) ≤ (Q : ℝ) * ((D.factorial : ℝ) * (M : ℝ) * (qm : ℝ)) := by
        exact_mod_cast h2
      have hMR : (M : ℝ) = (Q : ℝ) ^ 2 := by simp only [M]; push_cast; rfl
      rw [hMR] at h3
      linarith
    have hqm_ub : (qm : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Nat.div_le_self q d).trans hq_le_X
    have hX_S : X = 2 * D.factorial * Q ^ 2 * (S ^ (2 * D ^ 2)) ^ (D - 1) := by
      change 2 * D.factorial * Q ^ 2 * R ^ (D - 1) = _
      rw [hR_Sk]
    have hlin_bound : ∑ u ∈ Finset.Icc 1 U, linBound R γ u ≤
        32 * (D.factorial : ℝ) ^ 2 * (D : ℝ) ^ 3 * (Q : ℝ) ^ 4 * (S : ℝ) * (U : ℝ) :=
      hlin_sum.trans (danicic_lin_bound D Q S R U X qm hD hQ hS_pos hR_pos hqm_pos
        rfl rfl hX_S hqm_lb hqm_ub)
    have hLHS : (3 * (R : ℝ) / (8 * (Q : ℝ) ^ 2)) ^ (2 ^ (D - 1)) ≤
        ‖∑ r ∈ Finset.Icc 1 R, e ((k0 : ℝ) * α * (r : ℝ) ^ D)‖ ^ (2 ^ (D - 1)) :=
      pow_le_pow_left₀ (by positivity) hk0_lb _
    have hfull :
        (3 * (R : ℝ) / (8 * (Q : ℝ) ^ 2)) ^ (2 ^ (D - 1)) ≤
          (4 : ℝ) ^ (2 ^ (D - 1) - 1) * (R : ℝ) ^ (2 ^ (D - 1) - 1) +
          (4 : ℝ) ^ (2 ^ (D - 1) - 1) * (R : ℝ) ^ (2 ^ (D - 1) - (D - 1) - 1) *
            ((KD : ℝ) * (S : ℝ) ^ ((D - 1) * (D - 2)) *
              (32 * (D.factorial : ℝ) ^ 2 * (D : ℝ) ^ 3 * (Q : ℝ) ^ 4 * (S : ℝ) * (U : ℝ))) := by
      have hstep := hweyl_sum_le.trans (mul_le_mul_of_nonneg_left hlin_bound (by positivity))
      calc (3 * (R : ℝ) / (8 * (Q : ℝ) ^ 2)) ^ (2 ^ (D - 1))
          ≤ ‖∑ r ∈ Finset.Icc 1 R, e ((k0 : ℝ) * α * (r : ℝ) ^ D)‖ ^ (2 ^ (D - 1)) := hLHS
        _ ≤ (4 : ℝ) ^ (2 ^ (D - 1) - 1) * (R : ℝ) ^ (2 ^ (D - 1) - 1) +
            (4 : ℝ) ^ (2 ^ (D - 1) - 1) * (R : ℝ) ^ (2 ^ (D - 1) - (D - 1) - 1) *
              ∑ h ∈ Fintype.piFinset (fun _ : Fin (D - 1) => Finset.Ico 1 R),
                ‖∑ r ∈ Finset.Icc 1 (R - ∑ i, h i),
                  e (iterDiff h (fun n => (k0 : ℝ) * α * (n : ℝ) ^ D) r)‖ := hweyl
        _ ≤ (4 : ℝ) ^ (2 ^ (D - 1) - 1) * (R : ℝ) ^ (2 ^ (D - 1) - 1) +
            (4 : ℝ) ^ (2 ^ (D - 1) - 1) * (R : ℝ) ^ (2 ^ (D - 1) - (D - 1) - 1) *
              ((KD : ℝ) * (S : ℝ) ^ ((D - 1) * (D - 2)) *
                (32 * (D.factorial : ℝ) ^ 2 * (D : ℝ) ^ 3 * (Q : ℝ) ^ 4 * (S : ℝ) * (U : ℝ))) := by
            gcongr
    exact danicic_final_contradiction D Q S R U KD hD hQ rfl hR_Sk rfl rfl hfull

end DanicicProof

theorem OMA.solution :
    OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2_H2_R1.H2 := by
  intro D hD α Q hQ
  rcases lt_or_ge Q 2 with hQ1 | hQ2
  · have hEq : Q = 1 := by omega
    subst hEq
    refine ⟨1, round α, le_rfl, by rw [one_pow], ?_⟩
    have h := abs_sub_round α
    simp only [Nat.cast_one, one_pow, mul_one, inv_one]
    linarith
  · obtain ⟨r, n, hr1, hrR, hdist⟩ := DanicicProof.danicic_ge_two D hD α Q hQ2
    have hexp := DanicicProof.exp_R_le_target D hD
    exact ⟨r, n, hr1, hrR.trans (Nat.pow_le_pow_right (by omega) hexp), hdist⟩
