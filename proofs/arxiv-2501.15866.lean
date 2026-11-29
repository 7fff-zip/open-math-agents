import OMAStatements.S_arxiv_2501_15866

namespace Proof_S_arxiv_2501_15866

open scoped BigOperators
open Filter Complex

private theorem triangle_succ (n : ℕ) :
    (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

private theorem triangle_twice (n : ℕ) :
    2 * (n * (n + 1) / 2) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [triangle_succ, Nat.mul_add, ih]
      ring

private noncomputable def term (q : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  (q : ℂ) ^ (n * (n + 1) / 2) * z ^ n

private theorem term_zero (q : ℝ) (z : ℂ) : term q z 0 = 1 := by
  simp [term]

private theorem term_succ (q : ℝ) (z : ℂ) (n : ℕ) :
    term q z (n + 1) = term q z n * ((q : ℂ) ^ (n + 1) * z) := by
  simp only [term, triangle_succ, pow_add, pow_one]
  ring

private theorem norm_term_succ {q : ℝ} (hq : 0 ≤ q) (z : ℂ) (n : ℕ) :
    ‖term q z (n + 1)‖ = ‖term q z n‖ * (q ^ (n + 1) * ‖z‖) := by
  rw [term_succ]
  simp [norm_pow, abs_of_nonneg hq]

private theorem tendsto_term_ratio {q : ℝ} (hq : 0 < q) (hq' : q < 1) (z : ℂ) :
    Tendsto (fun n : ℕ ↦ q ^ (n + 1) * ‖z‖) atTop (nhds 0) := by
  simpa [pow_succ, mul_assoc] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mul_const (q * ‖z‖)

private theorem summable_term {q : ℝ} (hq : 0 < q) (hq' : q < 1) (z : ℂ) :
    Summable (term q z) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [(tendsto_term_ratio hq hq' z).eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn
  rw [norm_term_succ hq.le, mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hn.le (norm_nonneg _)

-- Multiplication by 1 - z expresses the series using consecutive coefficient differences.
private theorem disk_bound {q : ℝ} (hq : 0 < q) (hq' : q < 1) {z : ℂ}
    (hi : z.im ≠ 0) (hz : ‖z‖ ≤ 1) :
    OMA.S_arxiv_2501_15866.partialTheta q z ≠ 0 := by
  let c : ℕ → ℝ := fun n ↦ q ^ (n * (n + 1) / 2)
  let d : ℕ → ℝ := fun n ↦ c n - c (n + 1)
  let g : ℕ → ℂ := fun n ↦ (d n : ℂ) * z ^ (n + 1)
  have hd (n : ℕ) : 0 ≤ d n := by
    apply sub_nonneg.mpr
    apply pow_le_pow_of_le_one hq.le hq'.le
    rw [triangle_succ]
    omega
  have hc : Summable c := by
    have hs := (summable_term hq hq' 1).norm
    simpa [c, term, norm_pow, abs_of_nonneg hq.le] using hs
  have hcs : Summable (fun n ↦ c (n + 1)) := (summable_nat_add_iff 1).2 hc
  have hds : Summable d := hc.sub hcs
  have hdt : ∑' n, d n = 1 := by
    rw [show d = (fun n ↦ c n - c (n + 1)) by rfl, hc.tsum_sub hcs]
    have h := hc.tsum_eq_zero_add
    have h0 : c 0 = 1 := by simp [c]
    rw [h0] at h
    linarith
  have hg (n : ℕ) : g n = z * term q z n - term q z (n + 1) := by
    simp only [g, d, c, term, Complex.ofReal_sub, Complex.ofReal_pow, pow_succ z]
    ring
  have hs := summable_term hq hq' z
  have hss : Summable (fun n ↦ term q z (n + 1)) := (summable_nat_add_iff 1).2 hs
  have hgs : Summable g := by
    change Summable (fun n ↦ g n)
    simp_rw [hg]
    exact (hs.mul_left z).sub hss
  have hlt : (∑' n, (g n).re) < ∑' n, d n := by
    refine Summable.tsum_lt_tsum (i := 0) ?_ ?_ (Complex.hasSum_re hgs.hasSum).summable hds
    · intro n
      calc
        (g n).re ≤ ‖g n‖ := Complex.re_le_norm _
        _ = d n * ‖z‖ ^ (n + 1) := by
          simp [g, norm_pow, abs_of_nonneg (hd n)]
        _ ≤ d n := mul_le_of_le_one_right (hd n) (pow_le_one₀ (norm_nonneg _) hz)
    · have hre : z.re < 1 := by
        have h := Complex.sq_norm_sub_sq_re z
        have hpos : 0 < z.im ^ 2 := sq_pos_of_ne_zero hi
        have hnorm := norm_nonneg z
        nlinarith [Complex.re_le_norm z]
      have h0 : d 0 = 1 - q := by norm_num [d, c]
      simp only [g, Complex.re_ofReal_mul, pow_one, zero_add]
      rw [h0]
      exact mul_lt_of_lt_one_right (sub_pos.mpr hq') hre
  intro he
  change (∑' n, term q z n) = 0 at he
  have hsum : (∑' n, g n) = 1 := by
    simp_rw [hg]
    rw [(hs.mul_left z).tsum_sub hss, tsum_mul_left, he, mul_zero]
    have ht := hs.tsum_eq_zero_add
    rw [he, term_zero] at ht
    linear_combination ht
  rw [← Complex.re_tsum hgs, hsum, Complex.one_re, hdt] at hlt
  exact (lt_irrefl _ hlt)

private theorem geometric_bound {f : ℕ → ℂ} {C r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ n, ‖f n‖ ≤ C * r ^ n) :
    Summable f ∧ ‖∑' n, f n‖ ≤ C * (1 - r)⁻¹ := by
  have hg := (summable_geometric_of_lt_one hr hr').mul_left C
  have hf := hg.of_norm_bounded h
  refine ⟨hf, (norm_tsum_le_tsum_norm hf.norm).trans ?_⟩
  simpa only [tsum_mul_left, tsum_geometric_of_lt_one hr hr'] using hf.norm.tsum_mono hg h

private noncomputable def bilateralTerm (a : ℝ) (u : ℂ) (n : ℤ) : ℂ :=
  Complex.exp (-(a : ℂ) / 2 * (n : ℂ)^2 + u * n)

private theorem bilateral_term_nonneg {q : ℝ} (hq : 0 < q) {z : ℂ} (hz : z ≠ 0)
    (n : ℕ) :
    bilateralTerm (-Real.log q) (Complex.log z - ((-Real.log q : ℝ) : ℂ) / 2) n =
      term q z n := by
  have ht : (2 : ℂ) * (↑(n * (n + 1) / 2) : ℂ) = (n : ℂ) * ((n : ℂ) + 1) := by
    exact_mod_cast triangle_twice n
  have h : (-(↑(-Real.log q) : ℂ) / 2 * ((n : ℂ)^2) +
      (Complex.log z - (↑(-Real.log q) : ℂ) / 2) * n) =
      (↑(n * (n + 1) / 2) : ℂ) * (↑(Real.log q) : ℂ) + (n : ℂ) * Complex.log z := by
    push_cast
    linear_combination (-(↑(Real.log q) : ℂ) / 2) * ht
  rw [bilateralTerm, Int.cast_natCast, h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul,
    ← Complex.ofReal_exp, Real.exp_log hq, Complex.exp_log hz]
  rfl

-- The negative-index terms form a tail dominated by a geometric series.
private theorem bilateral_negative_bound {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 5 ≤ ‖z‖) :
    Summable (fun n : ℕ ↦ bilateralTerm a (Complex.log z - (a : ℂ) / 2) (-(n + 1))) ∧
      ‖∑' n : ℕ, bilateralTerm a (Complex.log z - (a : ℂ) / 2) (-(n + 1))‖ ≤ 1 / 4 := by
  have hR : 0 < ‖z‖ := by linarith
  have hpow : Real.exp (-Real.log ‖z‖) ≤ 1 / 5 := by
    rw [Real.exp_neg, Real.exp_log hR]
    exact inv_le_comm₀ hR (by norm_num) |>.2 (by simpa using hz)
  have h := geometric_bound (C := 1 / 5) (r := 1 / 5) (by norm_num) (by norm_num) (f :=
    fun n : ℕ ↦ bilateralTerm a (Complex.log z - (a : ℂ) / 2) (-(n + 1))) ?_
  · have hc : (1 / 5 : ℝ) * (1 - 1 / 5)⁻¹ = 1 / 4 := by norm_num
    rwa [hc] at h
  · intro n
    have hcalc : ‖bilateralTerm a (Complex.log z - (a : ℂ) / 2) (-(↑n + 1))‖ =
        Real.exp (-a / 2 * ((n : ℝ) + 1) * n - ((n : ℝ) + 1) * Real.log ‖z‖) := by
      rw [bilateralTerm, Complex.norm_exp]
      push_cast
      simp [pow_two, Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.log_re]
      ring
    rw [hcalc, ← pow_succ']
    calc
      _ ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (-Real.log ‖z‖)) := by
        apply Real.exp_le_exp.mpr
        push_cast
        have hp := mul_nonneg (mul_nonneg ha.le (show 0 ≤ (n : ℝ) + 1 by positivity))
          (show 0 ≤ (n : ℝ) by positivity)
        nlinarith
      _ = Real.exp (-Real.log ‖z‖) ^ (n + 1) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hpow _

private noncomputable def transformed (t v d : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (((-Real.pi / t : ℝ) : ℂ) * ((n : ℂ) - (v : ℂ) + (d : ℂ) * I)^2)

private theorem transformed_norm (t v d : ℝ) (n : ℤ) :
    ‖transformed t v d n‖ = Real.exp ((Real.pi / t) * (d^2 - ((n : ℝ) - v)^2)) := by
  rw [transformed, Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

private theorem exp_neg_four_bound : Real.exp (-4) ≤ 1 / 16 := by
  rw [Real.exp_neg]
  have h : Real.exp 4 = Real.exp 1 ^ (4 : ℕ) := by
    simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 4
  rw [h]
  have he : 2 ≤ Real.exp 1 := Real.exp_one_gt_two.le
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he 4
  exact (inv_le_comm₀ (by positivity) (by norm_num)).2 (by norm_num at hp ⊢; exact hp)

private theorem transformed_term_bound {t v d : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (hv : |v| ≤ 1 / 4) {n : ℤ} (hn : 1 ≤ |(n : ℝ)|) :
    ‖transformed t v d n‖ ≤ ‖transformed t v d 0‖ * Real.exp (-4 * |(n : ℝ)|) := by
  rw [transformed_norm, transformed_norm, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [Int.cast_zero, zero_sub, neg_sq]
  have hp : 8 ≤ Real.pi / t := (le_div_iff₀ ht).2 (by linarith [Real.pi_gt_three])
  have hm : (n : ℝ) * v ≤ |(n : ℝ)| * (1 / 4) := calc
    _ ≤ |(n : ℝ) * v| := le_abs_self _
    _ = |(n : ℝ)| * |v| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  have hx : |(n : ℝ)| / 2 ≤ ((n : ℝ) - v)^2 - v^2 := by
    have ha := mul_nonneg (abs_nonneg (n : ℝ)) (sub_nonneg.mpr hn)
    nlinarith only [ha, hm, sq_abs (n : ℝ)]
  have hy := mul_le_mul hp hx (by positivity : 0 ≤ |(n : ℝ)| / 2)
    (le_trans (by norm_num : (0 : ℝ) ≤ 8) hp)
  nlinarith only [hy]

private theorem transformed_sum_bound {t v d : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (hv : |v| ≤ 1 / 4) :
    ‖transformed t v d 0‖ * (13 / 15) ≤ ‖∑' n : ℤ, transformed t v d n‖ := by
  let C := ‖transformed t v d 0‖
  have hpoint (n : ℕ) (m : ℤ) (hm : |(m : ℝ)| = (n : ℝ) + 1) :
      ‖transformed t v d m‖ ≤ (C / 16) * (1 / 16 : ℝ)^n := by
    have hm' : 1 ≤ |(m : ℝ)| := by
      rw [hm]
      linarith [show (0 : ℝ) ≤ n by positivity]
    refine (transformed_term_bound ht ht' hv hm').trans ?_
    have he : Real.exp (-4 * |(m : ℝ)|) = Real.exp (-4) ^ (n + 1) := by
      rw [← Real.exp_nat_mul, hm]
      push_cast
      ring_nf
    rw [he]
    calc
      _ ≤ C * (1 / 16 : ℝ) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_four_bound _)
          (norm_nonneg _)
      _ = _ := by rw [pow_succ']; ring
  have hp := geometric_bound (C := C / 16) (r := 1 / 16) (by norm_num) (by norm_num)
    (f := fun n : ℕ ↦ transformed t v d ((n : ℤ) + 1))
    (fun n ↦ hpoint n _ (by push_cast; rw [abs_of_nonneg (by positivity)]))
  have hn := geometric_bound (C := C / 16) (r := 1 / 16) (by norm_num) (by norm_num)
    (f := fun n : ℕ ↦ transformed t v d (-((n : ℤ) + 1)))
    (fun n ↦ hpoint n _ (by push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]))
  have hc : C / 16 * (1 - 1 / 16 : ℝ)⁻¹ = C / 15 := by ring
  rw [hc] at hp hn
  have hpos : Summable (fun n : ℕ ↦ transformed t v d (n : ℤ)) := by
    apply (summable_nat_add_iff 1).1
    simpa only [Nat.cast_add, Nat.cast_one] using hp.1
  have hsplit : (∑' n : ℤ, transformed t v d n) =
      transformed t v d 0 + (∑' n : ℕ, transformed t v d ((n : ℤ) + 1)) +
        ∑' n : ℕ, transformed t v d (-((n : ℤ) + 1)) := by
    rw [tsum_of_nat_of_neg_add_one hpos hn.1, hpos.tsum_eq_zero_add]
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]
  have hnorm : C ≤ ‖∑' n : ℤ, transformed t v d n‖ + C / 15 + C / 15 := by
    let P := ∑' n : ℕ, transformed t v d ((n : ℤ) + 1)
    let N := ∑' n : ℕ, transformed t v d (-((n : ℤ) + 1))
    let B := ∑' n : ℤ, transformed t v d n
    have hzero : transformed t v d 0 = B - P - N := by
      dsimp [B, P, N]
      rw [hsplit]
      abel
    calc
      C = ‖B - P - N‖ := congrArg norm hzero
      _ ≤ ‖B - P‖ + ‖N‖ := norm_sub_le _ _
      _ ≤ ‖B‖ + C / 15 + C / 15 := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add (le_refl _) hp.2)
        exact hn.2
  change C * (13 / 15) ≤ _
  linarith

-- Apply the Gaussian transformation and bound the transformed sum by its term at zero.
private theorem bilateral_large_bound {a b φ : ℝ} (ha : 0 < a) (ha' : a ≤ 3 / 2)
    (hb : Real.log 5 ≤ b) (hφ : |φ| ≤ Real.pi / 2) :
    1 / 4 < ‖∑' n : ℤ, bilateralTerm a
      ((↑(b - a / 2) : ℂ) + (φ : ℂ) * I) n‖ := by
  let t := a / (2 * Real.pi)
  let v := φ / (2 * Real.pi)
  let d := (b - a / 2) / (2 * Real.pi)
  let u : ℂ := (↑(b - a / 2) : ℂ) + (φ : ℂ) * I
  have hπ := Real.pi_pos
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    linarith [Real.pi_gt_three]
  have hv : |v| ≤ 1 / 4 := by
    rw [show v = _ from rfl, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    linarith
  have hL : Real.pi / 2 ≤ Real.log 5 := by
    linarith [Real.pi_lt_d2, Real.log_five_gt_d9]
  have hL' : Real.log 5 ≤ 2 := by linarith [Real.log_five_lt_d9]
  have hsq : (b - a / 2)^2 ≥ (Real.log 5 - a / 2)^2 := by
    have hpos : 0 ≤ Real.log 5 - a / 2 := by linarith [Real.log_five_gt_d9]
    exact pow_le_pow_left₀ hpos (by linarith) _
  have hφsq : φ^2 ≤ (Real.log 5)^2 := by
    rw [← sq_abs φ]
    exact pow_le_pow_left₀ (abs_nonneg _) (hφ.trans hL) _
  have hExp : -1 ≤ (Real.pi / t) * (d^2 - v^2) := by
    have he : (Real.pi / t) * (d^2 - v^2) = ((b - a / 2)^2 - φ^2) / (2 * a) := by
      dsimp [t, d, v]
      field_simp [hπ.ne', ha.ne']
    rw [he]
    apply (le_div_iff₀ (by positivity : 0 < 2 * a)).2
    nlinarith [mul_le_mul_of_nonneg_left hL' ha.le, sq_nonneg a]
  have hC : 1 / 3 < ‖transformed t v d 0‖ := by
    rw [transformed_norm]
    simp only [Int.cast_zero, zero_sub, neg_sq]
    refine lt_of_lt_of_le ?_ (Real.exp_le_exp.mpr hExp)
    rw [Real.exp_neg]
    rw [one_div]
    exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 3) (Real.exp_pos 1)).2 Real.exp_one_lt_three
  have hsum := transformed_sum_bound ht ht' hv (d := d)
  have htcast : (t : ℂ) = (a : ℂ) / (2 * (Real.pi : ℂ)) := by
    simp [t, Complex.ofReal_div, Complex.ofReal_mul]
  have hleft (n : ℤ) :
      Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (n : ℂ)^2 +
        2 * (Real.pi : ℂ) * (u / ↑(2 * Real.pi : ℝ)) * n) = bilateralTerm a u n := by
    rw [bilateralTerm, htcast]
    congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hπ.ne']
  have hshift : I * (u / ↑(2 * Real.pi : ℝ)) = -(v : ℂ) + (d : ℂ) * I := by
    apply Complex.ext <;>
      simp only [u, v, d, Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re,
        Complex.div_ofReal_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.neg_re, Complex.neg_im, I_re, I_im,
        zero_mul, mul_zero, one_mul, mul_one, zero_sub, sub_zero, zero_add, add_zero, neg_zero]
  have hright (n : ℤ) :
      Complex.exp (-(Real.pi : ℂ) / (t : ℂ) *
        ((n : ℂ) + I * (u / ↑(2 * Real.pi : ℝ)))^2) = transformed t v d n := by
    have htneg : (↑(-Real.pi / t) : ℂ) = -(Real.pi : ℂ) / (t : ℂ) :=
      (Complex.ofReal_div (-Real.pi) t).trans
        (congrArg (fun x : ℂ ↦ x / (t : ℂ)) (Complex.ofReal_neg _))
    rw [transformed, htneg, hshift]
    congr 2
    ring
  have h := Complex.tsum_exp_neg_quadratic (a := (t : ℂ)) (by simpa using ht)
    (u / ↑(2 * Real.pi : ℝ))
  simp_rw [hleft, hright] at h
  change 1 / 4 < ‖∑' n : ℤ, bilateralTerm a u n‖
  rw [h, norm_mul, norm_div, norm_one]
  have hfactor : 1 ≤ 1 / ‖(t : ℂ) ^ (1 / 2 : ℂ)‖ := by
    rw [show (1 / 2 : ℂ) = (↑(1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real,
      Complex.norm_of_nonneg ht.le]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).2
      (by simpa using Real.rpow_le_one ht.le (by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2))
  refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left (norm_nonneg _) hfactor)
  linarith

private theorem large_q_bound {q : ℝ} (hq : 0 < q) (hq' : q < 1) (hq4 : 1 / 4 ≤ q)
    {z : ℂ} (hre : 0 ≤ z.re) (hz : 5 ≤ ‖z‖) :
    OMA.S_arxiv_2501_15866.partialTheta q z ≠ 0 := by
  let a := -Real.log q
  let u := Complex.log z - (a : ℂ) / 2
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hq hq')
  have ha' : a ≤ 3 / 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) hq4
    rw [one_div, Real.log_inv, Real.log_four_eq] at h
    dsimp [a]
    linarith [Real.log_two_lt_d9]
  have hz' : z ≠ 0 := by
    intro he
    norm_num [he] at hz
  have hu : u = (↑(Real.log ‖z‖ - a / 2) : ℂ) + (z.arg : ℂ) * I := by
    apply Complex.ext <;> simp [u, Complex.log_re, Complex.log_im, Complex.mul_re, Complex.mul_im]
  have hlarge : 1 / 4 < ‖∑' n : ℤ, bilateralTerm a u n‖ := by
    rw [hu]
    exact bilateral_large_bound ha ha' (Real.log_le_log (by norm_num) hz)
      (Complex.abs_arg_le_pi_div_two_iff.2 hre)
  have hneg := bilateral_negative_bound ha hz
  have hterm (n : ℕ) : bilateralTerm a u n = term q z n :=
    bilateral_term_nonneg hq hz' n
  have hpos : Summable (fun n : ℕ ↦ bilateralTerm a u n) := by
    simp_rw [hterm]
    exact summable_term hq hq' z
  intro hzero
  change (∑' n, term q z n) = 0 at hzero
  rw [tsum_of_nat_of_neg_add_one hpos hneg.1] at hlarge
  simp_rw [hterm] at hlarge
  rw [hzero, zero_add] at hlarge
  exact (not_lt_of_ge hneg.2) hlarge

private theorem prefix_bound (f : ℕ → ℂ) (k : ℕ)
    (h : ∀ j < k, ‖f j‖ ≤ (1 / 4) * ‖f (j + 1)‖) :
    ‖∑ j ∈ Finset.range k, f j‖ ≤ ‖f k‖ / 3 := by
  induction k with
  | zero =>
      simp
      positivity
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hp := ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))
      have hk := h k (Nat.lt_succ_self k)
      exact (norm_add_le _ _).trans (by linarith)

private theorem normalized_re_bound {w x : ℂ} (hw : w ≠ 0) (h : ‖x‖ ≤ ‖w‖ / 3) :
    -(1 / 3 : ℝ) ≤ (w⁻¹ * x).re := by
  have hn : ‖w⁻¹ * x‖ ≤ 1 / 3 := by
    rw [norm_mul, norm_inv]
    calc
      _ ≤ ‖w‖⁻¹ * (‖w‖ / 3) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [← mul_div_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hre := (abs_le.mp (Complex.abs_re_le_norm (w⁻¹ * x))).1
  linarith

private theorem small_q_bound {q : ℝ} (hq : 0 < q) (hq4 : q ≤ 1 / 4)
    {z : ℂ} (hre : 0 ≤ z.re) (hz : z ≠ 0) :
    OMA.S_arxiv_2501_15866.partialTheta q z ≠ 0 := by
  let f := term q z
  have hq' : q < 1 := by linarith
  have hs := summable_term hq hq' z
  have hf (j : ℕ) : f j ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hq.ne')) (pow_ne_zero _ hz)
  have hstep (j : ℕ) : ‖f (j + 1)‖ = ‖f j‖ * (q ^ (j + 1) * ‖z‖) :=
    norm_term_succ hq.le z j
  have hratio (i j : ℕ) (hij : i ≤ j) : q ^ j * ‖z‖ ≤ q ^ i * ‖z‖ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le hq'.le hij) (norm_nonneg _)
  have horder : ∃ n : ℕ, q ^ (n + 1) * ‖z‖ ≤ 1 := by
    exact ((tendsto_term_ratio hq hq' z).eventually_le_const zero_lt_one).exists
  classical
  -- Center the series where its successive term norms first stop increasing.
  let n := Nat.find horder
  have hn : q ^ (n + 1) * ‖z‖ ≤ 1 := Nat.find_spec horder
  have hbefore (m : ℕ) (hm : n = m + 1) : 1 ≤ q ^ (m + 1) * ‖z‖ := by
    have hmn : m < Nat.find horder := by
      change m < n
      rw [hm]
      exact Nat.lt_succ_self m
    have hh := Nat.find_min horder hmn
    exact le_of_lt (lt_of_not_ge hh)
  have hscaled_re (j : ℕ) : 0 ≤ (((q : ℂ) ^ j) * z).re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    exact mul_nonneg (pow_nonneg hq.le _) hre
  have hnext : 0 ≤ ((f n)⁻¹ * f (n + 1)).re := by
    rw [show f (n + 1) = f n * ((q : ℂ) ^ (n + 1) * z) from term_succ q z n,
      ← mul_assoc, inv_mul_cancel₀ (hf n), one_mul]
    exact hscaled_re _
  -- The adjacent terms have nonnegative real parts after normalization.
  -- Each tail beyond them contributes at most one third in modulus.
  have hleft : -(1 / 3 : ℝ) ≤ ((f n)⁻¹ * (∑ j ∈ Finset.range n, f j)).re := by
    cases hn' : n with
    | zero => simp
    | succ m =>
      have hm := hbefore m hn'
      have hp := prefix_bound f m (fun j hj ↦ ?_)
      · have hfm : ‖f m‖ ≤ ‖f (m + 1)‖ := by
          rw [hstep]
          exact le_mul_of_one_le_right (norm_nonneg _) hm
        have hbnd : ‖∑ j ∈ Finset.range m, f j‖ ≤ ‖f (m + 1)‖ / 3 := by
          exact hp.trans (div_le_div_of_nonneg_right hfm (by norm_num))
        have hnorm := normalized_re_bound (hf (m + 1)) hbnd
        have hprev : 0 ≤ ((f (m + 1))⁻¹ * f m).re := by
          have he : (f (m + 1))⁻¹ * f m = (((q : ℂ) ^ (m + 1)) * z)⁻¹ := by
            rw [show f (m + 1) = f m * ((q : ℂ) ^ (m + 1) * z) from term_succ q z m,
              mul_inv, mul_right_comm, inv_mul_cancel₀ (hf m), one_mul]
          rw [he, Complex.inv_re]
          exact div_nonneg (hscaled_re _) (Complex.normSq_nonneg _)
        rw [Finset.sum_range_succ, mul_add, Complex.add_re]
        linarith
      · have hlarge : 1 ≤ q ^ (j + 2) * ‖z‖ := hm.trans (hratio _ _ (by omega))
        calc
          ‖f j‖ ≤ ‖f j‖ * (q ^ (j + 2) * ‖z‖) :=
            le_mul_of_one_le_right (norm_nonneg _) hlarge
          _ = q * ‖f (j + 1)‖ := by rw [hstep, show j + 2 = (j + 1) + 1 by omega, pow_succ]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hq4 (norm_nonneg _)
  have hrstep (j : ℕ) (hj : n + 1 ≤ j) : ‖f (j + 1)‖ ≤ ‖f j‖ * (1 / 4) := by
    rw [hstep]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ q ^ (n + 2) * ‖z‖ := hratio _ _ (by omega)
      _ = (q ^ (n + 1) * ‖z‖) * q := by rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; ring
      _ ≤ 1 * q := mul_le_mul_of_nonneg_right hn hq.le
      _ ≤ _ := by simpa using hq4
  have hpoint (k : ℕ) : ‖f (k + (n + 2))‖ ≤ (‖f n‖ / 4) * (1 / 4 : ℝ)^k := by
    induction k with
    | zero =>
      rw [zero_add, pow_zero, mul_one, div_eq_mul_inv]
      refine (hrstep (n + 1) le_rfl).trans ?_
      rw [hstep n]
      have hfirst := mul_le_of_le_one_right (norm_nonneg (f n)) hn
      simpa only [one_div] using
        mul_le_mul_of_nonneg_right hfirst (by norm_num : (0 : ℝ) ≤ 1 / 4)
    | succ k ih =>
      rw [Nat.succ_add, Nat.succ_eq_add_one, pow_succ]
      refine (hrstep (k + (n + 2)) (by omega)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ih (by norm_num)
  have htail := (geometric_bound (C := ‖f n‖ / 4) (r := 1 / 4)
    (by norm_num) (by norm_num) hpoint).2
  have ht : ‖∑' k, f (k + (n + 2))‖ ≤ ‖f n‖ / 3 := by
    refine htail.trans_eq ?_
    ring
  have hright := normalized_re_bound (hf n) ht
  intro hzero
  change (∑' j, f j) = 0 at hzero
  have hsum := hs.sum_add_tsum_nat_add (n + 2)
  change (∑ j ∈ Finset.range (n + 2), f j) + (∑' k, f (k + (n + 2))) = ∑' j, f j at hsum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hzero] at hsum
  have he := congrArg (fun w : ℂ ↦ ((f n)⁻¹ * w).re) hsum
  simp only [mul_add, Complex.add_re, mul_zero, Complex.zero_re, inv_mul_cancel₀ (hf n),
    Complex.one_re] at he
  linarith

end Proof_S_arxiv_2501_15866

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_15866.main := by
  intro q hq hq' z hi hre hzero
  constructor
  · by_contra! h
    exact Proof_S_arxiv_2501_15866.disk_bound hq hq' hi h hzero
  · by_contra! h
    rcases le_or_gt (1 / 4 : ℝ) q with hq4 | hq4
    · exact Proof_S_arxiv_2501_15866.large_q_bound hq hq' hq4 hre h hzero
    · have hz : z ≠ 0 := by
        intro he
        simp [he] at hi
      exact Proof_S_arxiv_2501_15866.small_q_bound hq hq4.le hre hz hzero
