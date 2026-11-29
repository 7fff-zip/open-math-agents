import OMAStatements.S_oeis_a273991

namespace OMA.S_oeis_a273991.Proof

open scoped BigOperators Topology
open Real Filter MeasureTheory Set

private lemma hasSum_exp_series (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  rwa [← Real.exp_eq_exp_ℝ] at h

private lemma tsum_comp_le_tsum {f : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι)
    (hf : Summable f) (hnn : ∀ n, 0 ≤ f n) :
    Summable (f ∘ ι) ∧ ∑' k, f (ι k) ≤ ∑' n, f n := by
  have hsum : Summable (f ∘ ι) := hf.comp_injective hι
  refine ⟨hsum, ?_⟩
  refine le_of_tendsto hsum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun N => ?_)
  have heq : ∑ k ∈ Finset.range N, f (ι k) = ∑ n ∈ (Finset.range N).image ι, f n :=
    (Finset.sum_image (fun _ _ _ _ h => hι h)).symm
  dsimp only [Function.comp_apply]
  rw [heq]
  exact hf.sum_le_tsum _ (fun n _ => hnn n)

private lemma two_mul_fac_le (k : ℕ) : (2 * k).factorial ≤ 2 ^ (2 * k) * k.factorial ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have h2 : 2 ^ (2 * (k + 1)) * (k + 1).factorial ^ 2 =
        4 * (k + 1) ^ 2 * (2 ^ (2 * k) * k.factorial ^ 2) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, Nat.factorial_succ]
      ring
    rw [h1, h2]
    have h3 : (2 * k + 2) * (2 * k + 1) ≤ 4 * (k + 1) ^ 2 := by nlinarith
    exact Nat.mul_le_mul h3 ih

private lemma two_mul_add_one_fac_le (k : ℕ) :
    (2 * k + 1).factorial ≤ 2 ^ (2 * k + 1) * k.factorial * (k + 1).factorial := by
  rw [Nat.factorial_succ]
  have h1 := two_mul_fac_le k
  have h2 : 2 ^ (2 * k + 1) * k.factorial * (k + 1).factorial =
      (2 * k + 2) * (2 ^ (2 * k) * k.factorial ^ 2) := by
    rw [pow_succ, Nat.factorial_succ]
    ring
  rw [h2]
  exact Nat.mul_le_mul (by omega) h1

private noncomputable def I1 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (x / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))

private lemma I0_term_le_exp_term {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (x / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2) ≤ x ^ (2 * k) / ((2 * k).factorial : ℝ) := by
  have hfac : ((2 * k).factorial : ℝ) ≤ (2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) ^ 2 := by
    exact_mod_cast two_mul_fac_le k
  rw [div_pow, div_div]
  exact div_le_div_of_nonneg_left (pow_nonneg hx _) (by positivity) hfac

private lemma I1_term_le_exp_term {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (x / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) ≤
      x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
  have hfac : ((2 * k + 1).factorial : ℝ) ≤
      (2 : ℝ) ^ (2 * k + 1) * (k.factorial : ℝ) * ((k + 1).factorial : ℝ) := by
    exact_mod_cast two_mul_add_one_fac_le k
  rw [div_pow, div_div]
  have hmul : (2 : ℝ) ^ (2 * k + 1) * ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) =
      (2 : ℝ) ^ (2 * k + 1) * (k.factorial : ℝ) * ((k + 1).factorial : ℝ) := by ring
  rw [hmul]
  exact div_le_div_of_nonneg_left (pow_nonneg hx _) (by positivity) hfac

private lemma summable_I0_series (x : ℝ) :
    Summable (fun k : ℕ => (x / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) := by
  have hexp : Summable (fun n : ℕ => |x| ^ n / (n.factorial : ℝ)) := (hasSum_exp_series |x|).summable
  have hcomp : Summable (fun k : ℕ => |x| ^ (2 * k) / ((2 * k).factorial : ℝ)) :=
    hexp.comp_injective (fun a b h => by omega)
  refine Summable.of_norm_bounded hcomp (fun k => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ) ^ 2)]
  exact I0_term_le_exp_term (abs_nonneg x) k

private lemma summable_I1_series (x : ℝ) :
    Summable (fun k : ℕ => (x / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) := by
  have hexp : Summable (fun n : ℕ => |x| ^ n / (n.factorial : ℝ)) := (hasSum_exp_series |x|).summable
  have hcomp : Summable (fun k : ℕ => |x| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) :=
    hexp.comp_injective (fun a b h => by omega)
  refine Summable.of_norm_bounded hcomp (fun k => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ) * ((k + 1).factorial : ℝ))]
  exact I1_term_le_exp_term (abs_nonneg x) k

private lemma I0_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ I0 x :=
  tsum_nonneg (fun k => div_nonneg (pow_nonneg (by linarith) _) (sq_nonneg _))

private lemma I1_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ I1 x :=
  tsum_nonneg (fun k => div_nonneg (pow_nonneg (by linarith) _) (by positivity))

private lemma I0_le_exp {x : ℝ} (hx : 0 ≤ x) : I0 x ≤ Real.exp x := by
  have hexp := hasSum_exp_series x
  have hcomp := tsum_comp_le_tsum (ι := fun k => 2 * k) (fun a b h => by dsimp at h; omega)
    hexp.summable (fun n => div_nonneg (pow_nonneg hx _) (by positivity))
  calc I0 x ≤ ∑' k : ℕ, x ^ (2 * k) / ((2 * k).factorial : ℝ) :=
        (summable_I0_series x).tsum_le_tsum (fun k => I0_term_le_exp_term hx k) hcomp.1
    _ ≤ ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := hcomp.2
    _ = Real.exp x := hexp.tsum_eq

private lemma I1_le_exp {x : ℝ} (hx : 0 ≤ x) : I1 x ≤ Real.exp x := by
  have hexp := hasSum_exp_series x
  have hcomp := tsum_comp_le_tsum (ι := fun k => 2 * k + 1) (fun a b h => by dsimp at h; omega)
    hexp.summable (fun n => div_nonneg (pow_nonneg hx _) (by positivity))
  calc I1 x ≤ ∑' k : ℕ, x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) :=
        (summable_I1_series x).tsum_le_tsum (fun k => I1_term_le_exp_term hx k) hcomp.1
    _ ≤ ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := hcomp.2
    _ = Real.exp x := hexp.tsum_eq

private lemma hasDerivAt_I0 (x : ℝ) : HasDerivAt I0 (I1 x) x := by
  let R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  let g : ℕ → ℝ → ℝ := fun k y => (y / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)
  let g' : ℕ → ℝ → ℝ := fun k y =>
    match k with
    | 0 => 0
    | m + 1 => (y / 2) ^ (2 * m + 1) / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ))
  let u : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | m + 1 => (R / 2) ^ (2 * m + 1) / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact summable_I1_series R
  have hderiv : ∀ k y, y ∈ Ioo (-R) R → HasDerivAt (g k) (g' k y) y := by
    intro k y _
    cases k with
    | zero =>
      simp only [g, g', mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, div_one]
      exact hasDerivAt_const y 1
    | succ m =>
      simp only [g, g']
      have hd1 : HasDerivAt (fun z : ℝ => z / 2) (1 / 2) y := (hasDerivAt_id y).div_const 2
      have hd2 := (hd1.pow (2 * (m + 1))).div_const (((m + 1).factorial : ℝ) ^ 2)
      have hval : ((2 * (m + 1) : ℕ) : ℝ) * (y / 2) ^ (2 * (m + 1) - 1) * (1 / 2) /
          (((m + 1).factorial : ℝ) ^ 2) =
          (y / 2) ^ (2 * m + 1) / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := by
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.factorial_succ]
        push_cast
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hm1, hmf]
      rwa [hval] at hd2
  have hbound : ∀ k y, y ∈ Ioo (-R) R → ‖g' k y‖ ≤ u k := by
    intro k y hy
    cases k with
    | zero => simp [g', u]
    | succ m =>
      simp only [g', u, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : (0 : ℝ) < (m.factorial : ℝ) * ((m + 1).factorial : ℝ))]
      have hyR : |y| ≤ R := le_of_lt (abs_lt.mpr hy)
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hyR (by norm_num)) _)
        (by positivity)
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hderiv hbound (show (0 : ℝ) ∈ Ioo (-R) R by constructor <;> linarith)
    (summable_I0_series 0) (show x ∈ Ioo (-R) R by constructor <;> linarith [le_abs_self x, neg_le_abs x])
  have hsum_eq : ∑' k : ℕ, g' k x = I1 x := by
    have hs : Summable (fun k => g' k x) := by
      rw [← summable_nat_add_iff 1]
      exact summable_I1_series x
    rw [hs.tsum_eq_zero_add]
    simp [g', I1]
  rw [← hsum_eq]
  exact htsum_deriv

private lemma hasDerivAt_mul_I1 (x : ℝ) : HasDerivAt (fun y => y * I1 y) (x * I0 x) x := by
  let R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  let g : ℕ → ℝ → ℝ := fun k y =>
    2 * (y / 2) ^ (2 * k + 2) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))
  let g' : ℕ → ℝ → ℝ := fun k y => y * ((y / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2))
  let u : ℕ → ℝ := fun k => R * ((R / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2))
  have hu : Summable u := (summable_I0_series R).mul_left R
  have hderiv : ∀ k y, y ∈ Ioo (-R) R → HasDerivAt (g k) (g' k y) y := by
    intro k y _
    simp only [g, g']
    have hd1 : HasDerivAt (fun z : ℝ => z / 2) (1 / 2) y := (hasDerivAt_id y).div_const 2
    have hd2 := (((hd1.pow (2 * k + 2)).const_mul 2).div_const
      ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)))
    have hval : 2 * (((2 * k + 2 : ℕ) : ℝ) * (y / 2) ^ (2 * k + 2 - 1) * (1 / 2)) /
        ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) =
        y * ((y / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2)) := by
      rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, pow_succ, Nat.factorial_succ]
      push_cast
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hk1, hkf]
    rwa [hval] at hd2
  have hbound : ∀ k y, y ∈ Ioo (-R) R → ‖g' k y‖ ≤ u k := by
    intro k y hy
    simp only [g', u, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ) ^ 2)]
    have hyR : |y| ≤ R := le_of_lt (abs_lt.mpr hy)
    exact mul_le_mul hyR
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hyR (by norm_num)) _)
        (by positivity))
      (by positivity) (le_of_lt hR)
  have hfun : (fun y : ℝ => y * I1 y) = fun y => ∑' k : ℕ, g k y := by
    funext y
    rw [I1, ← tsum_mul_left]
    congr 1
    funext k
    simp only [g, pow_succ]
    ring
  have hg0 : Summable (fun k => g k 0) := by
    have hzero : (fun k => g k 0) = fun _ => (0 : ℝ) := by
      funext k
      simp [g]
    rw [hzero]
    exact summable_zero
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hderiv hbound (show (0 : ℝ) ∈ Ioo (-R) R by constructor <;> linarith) hg0
    (show x ∈ Ioo (-R) R by constructor <;> linarith [le_abs_self x, neg_le_abs x])
  have hsum_eq : ∑' k : ℕ, g' k x = x * I0 x := by
    simp only [g', I0, tsum_mul_left]
  rw [hfun, ← hsum_eq]
  exact htsum_deriv

private lemma hasDerivAt_I1 {x : ℝ} (hx : x ≠ 0) : HasDerivAt I1 (I0 x - I1 x / x) x := by
  have hd := (hasDerivAt_mul_I1 x).div (hasDerivAt_id x) hx
  have hev : (fun y : ℝ => y * I1 y / y) =ᶠ[nhds x] I1 := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact mul_div_cancel_left₀ (I1 y) hy
  have hd' := hd.congr_of_eventuallyEq hev.symm
  dsimp only [id_eq] at hd'
  have hval : (x * I0 x * x - x * I1 x * 1) / x ^ 2 = I0 x - I1 x / x := by
    field_simp [hx]
  rwa [hval] at hd'

private lemma cosh_ge_split (t : ℝ) : 5 / 6 + (1 / 12) * Real.exp t ≤ Real.cosh t := by
  have h1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
  have h2 : Real.exp t / 2 ≤ Real.cosh t := by
    rw [Real.cosh_eq]
    have : 0 < Real.exp (-t) := Real.exp_pos (-t)
    linarith
  linarith

private lemma cosh_le_exp {t : ℝ} (ht : 0 ≤ t) : Real.cosh t ≤ Real.exp t := by
  rw [Real.cosh_eq]
  have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma exp_neg_mul_exp_le_pow {c : ℝ} (hc : 0 < c) (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    Real.exp (-c * Real.exp t) ≤ ((m : ℝ) / c) ^ m * Real.exp (-(m : ℝ) * t) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hy_pos : 0 < (c / m) * Real.exp t := by positivity
  have hle : (c / m) * Real.exp t ≤ Real.exp ((c / m) * Real.exp t) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  have hpow : ((c / m) * Real.exp t) ^ m ≤ Real.exp (c * Real.exp t) := by
    calc ((c / m) * Real.exp t) ^ m
        ≤ (Real.exp ((c / m) * Real.exp t)) ^ m := pow_le_pow_left₀ (le_of_lt hy_pos) hle m
      _ = Real.exp ((m : ℝ) * ((c / m) * Real.exp t)) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (c * Real.exp t) := by
          congr 1; field_simp [ne_of_gt hm_pos]
  have h1 : Real.exp (-c * Real.exp t) = (Real.exp (c * Real.exp t))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [h1]
  have h2 : (Real.exp (c * Real.exp t))⁻¹ ≤ (((c / m) * Real.exp t) ^ m)⁻¹ :=
    inv_anti₀ (pow_pos hy_pos m) hpow
  refine le_trans h2 (le_of_eq ?_)
  rw [mul_pow, mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg, ← inv_pow, inv_div]
  congr 1
  congr 1
  ring

private lemma exp_neg_mul_exp_le_half {c : ℝ} (hc : 0 < c) (t : ℝ) :
    Real.exp (-c * Real.exp t) ≤ (2 * c) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * t) := by
  have hpos : 0 < 2 * c * Real.exp t := by positivity
  have hle : 2 * c * Real.exp t ≤ Real.exp (2 * c * Real.exp t) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  have hpow : (2 * c * Real.exp t) ^ (1 / 2 : ℝ) ≤ Real.exp (c * Real.exp t) := by
    calc (2 * c * Real.exp t) ^ (1 / 2 : ℝ)
        ≤ (Real.exp (2 * c * Real.exp t)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (le_of_lt hpos) hle (by norm_num)
      _ = Real.exp (c * Real.exp t) := by
          rw [← Real.exp_mul]; congr 1; ring
  have h1 : Real.exp (-c * Real.exp t) = (Real.exp (c * Real.exp t))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [h1]
  have h2 : (Real.exp (c * Real.exp t))⁻¹ ≤ ((2 * c * Real.exp t) ^ (1 / 2 : ℝ))⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos hpos _) hpow
  refine le_trans h2 (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (le_of_lt (Real.exp_pos t)), mul_inv,
    ← Real.rpow_neg (by positivity), ← Real.exp_mul, ← Real.exp_neg]
  congr 1
  congr 1
  ring

private lemma integrableOn_cosh_pow_mul_exp {x : ℝ} (hx : 0 < x) (p : ℕ) :
    IntegrableOn (fun t : ℝ => Real.cosh t ^ p * Real.exp (-x * Real.cosh t)) (Ioi 0) := by
  have hc : 0 < x / 12 := by linarith
  have hbase : IntegrableOn (fun t : ℝ => (((p + 1 : ℕ) : ℝ) / (x / 12)) ^ (p + 1) *
      Real.exp (-(1 : ℝ) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0) 0).const_mul _
  refine hbase.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt (Real.cosh_pos t)) _)
    (le_of_lt (Real.exp_pos _)))]
  have hexp_le : Real.exp (-x * Real.cosh t) ≤ Real.exp (-(x / 12) * Real.exp t) := by
    apply Real.exp_le_exp.mpr
    have := cosh_ge_split t
    nlinarith
  have hpow_le : Real.cosh t ^ p ≤ Real.exp ((p : ℝ) * t) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (le_of_lt (Real.cosh_pos t)) (cosh_le_exp ht0) p
  have hbound := exp_neg_mul_exp_le_pow hc (p + 1) (by omega) t
  calc Real.cosh t ^ p * Real.exp (-x * Real.cosh t)
      ≤ Real.exp ((p : ℝ) * t) * Real.exp (-(x / 12) * Real.exp t) :=
        mul_le_mul hpow_le hexp_le (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
    _ ≤ Real.exp ((p : ℝ) * t) *
        ((((p + 1 : ℕ) : ℝ) / (x / 12)) ^ (p + 1) * Real.exp (-((p + 1 : ℕ) : ℝ) * t)) :=
        mul_le_mul_of_nonneg_left hbound (le_of_lt (Real.exp_pos _))
    _ = (((p + 1 : ℕ) : ℝ) / (x / 12)) ^ (p + 1) * Real.exp (-(1 : ℝ) * t) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2; push_cast; ring

private noncomputable def K1 (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-x * Real.cosh t)

private noncomputable def Kp (x : ℝ) : ℝ := -K1 x

private lemma K0_nonneg (x : ℝ) : 0 ≤ K0 x :=
  setIntegral_nonneg measurableSet_Ioi (fun _ _ => le_of_lt (Real.exp_pos _))

private lemma K1_nonneg (x : ℝ) : 0 ≤ K1 x :=
  setIntegral_nonneg measurableSet_Ioi (fun t _ =>
    mul_nonneg (le_of_lt (Real.cosh_pos t)) (le_of_lt (Real.exp_pos _)))

private lemma K0_le {x : ℝ} (hx : 0 < x) :
    K0 x ≤ 2 * (x / 6) ^ (-(1 / 2 : ℝ)) * Real.exp (-(5 / 6) * x) := by
  have hc : 0 < x / 12 := by linarith
  have hint_lhs : IntegrableOn (fun t : ℝ => Real.exp (-x * Real.cosh t)) (Ioi 0) := by
    simpa using integrableOn_cosh_pow_mul_exp hx 0
  have hint_rhs : IntegrableOn (fun t : ℝ =>
      Real.exp (-(5 / 6) * x) * ((2 * (x / 12)) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * t)))
      (Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _).const_mul _
  have hle : K0 x ≤ ∫ t in Ioi (0 : ℝ),
      Real.exp (-(5 / 6) * x) * ((2 * (x / 12)) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * t)) := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi (fun t _ => ?_)
    have hsplit : Real.exp (-x * Real.cosh t) ≤
        Real.exp (-(5 / 6) * x) * Real.exp (-(x / 12) * Real.exp t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := cosh_ge_split t
      nlinarith
    exact le_trans hsplit (mul_le_mul_of_nonneg_left (exp_neg_mul_exp_le_half hc t)
      (le_of_lt (Real.exp_pos _)))
  refine le_trans hle ?_
  rw [integral_const_mul, integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0]
  have h2c : 2 * (x / 12) = x / 6 := by ring
  rw [h2c]
  norm_num
  ring_nf
  rfl

private lemma K1_le {x : ℝ} (hx : 0 < x) :
    K1 x ≤ 12 * x⁻¹ * Real.exp (-(5 / 6) * x) := by
  have hc : 0 < x / 12 := by linarith
  have hint_lhs : IntegrableOn (fun t : ℝ => Real.cosh t * Real.exp (-x * Real.cosh t)) (Ioi 0) := by
    simpa using integrableOn_cosh_pow_mul_exp hx 1
  have hint_exp : IntegrableOn (fun t : ℝ => Real.exp t * Real.exp (-(x / 12) * Real.exp t)) (Ioi 0) := by
    have hbase : IntegrableOn (fun t : ℝ => ((2 : ℝ) / (x / 12)) ^ 2 * Real.exp (-(1 : ℝ) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0) 0).const_mul _
    refine hbase.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))]
    have hb := exp_neg_mul_exp_le_pow hc 2 (by omega) t
    calc Real.exp t * Real.exp (-(x / 12) * Real.exp t)
        ≤ Real.exp t * (((2 : ℝ) / (x / 12)) ^ 2 * Real.exp (-(2 : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left hb (le_of_lt (Real.exp_pos _))
      _ = ((2 : ℝ) / (x / 12)) ^ 2 * Real.exp (-(1 : ℝ) * t) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hval : ∫ t in Ioi (0 : ℝ), Real.exp t * Real.exp (-(x / 12) * Real.exp t) =
      (12 / x) * Real.exp (-(x / 12)) := by
    let g : ℝ → ℝ := fun t => -(12 / x) * Real.exp (-(x / 12) * Real.exp t)
    have hdg : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (Real.exp t * Real.exp (-(x / 12) * Real.exp t)) t := by
      intro t _
      have hd := (((Real.hasDerivAt_exp t).const_mul (-(x / 12))).exp).const_mul (-(12 / x))
      have hval : -(12 / x) * (Real.exp (-(x / 12) * Real.exp t) * (-(x / 12) * Real.exp t)) =
          Real.exp t * Real.exp (-(x / 12) * Real.exp t) := by
        field_simp [ne_of_gt hx]
      rw [hval] at hd
      exact hd
    have htend : Tendsto g atTop (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => -(x / 12) * Real.exp t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) Real.tendsto_exp_atTop
      have h2 := Real.tendsto_exp_atBot.comp h1
      simpa [g] using h2.const_mul (-(12 / x))
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hdg hint_exp htend
    simpa [g] using hftc
  have hle : K1 x ≤ ∫ t in Ioi (0 : ℝ),
      Real.exp (-(5 / 6) * x) * (Real.exp t * Real.exp (-(x / 12) * Real.exp t)) := by
    refine setIntegral_mono_on hint_lhs (hint_exp.const_mul _) measurableSet_Ioi (fun t ht => ?_)
    have hsplit : Real.exp (-x * Real.cosh t) ≤
        Real.exp (-(5 / 6) * x) * Real.exp (-(x / 12) * Real.exp t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := cosh_ge_split t
      nlinarith
    have hmul := mul_le_mul (cosh_le_exp (le_of_lt ht)) hsplit
      (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
    linarith
  refine le_trans hle ?_
  rw [integral_const_mul, hval]
  have hexp1 : Real.exp (-(x / 12)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hnn : 0 ≤ Real.exp (-(5 / 6) * x) * (12 / x) := by positivity
  calc Real.exp (-(5 / 6) * x) * (12 / x * Real.exp (-(x / 12)))
      = (Real.exp (-(5 / 6) * x) * (12 / x)) * Real.exp (-(x / 12)) := by ring
    _ ≤ (Real.exp (-(5 / 6) * x) * (12 / x)) * 1 := mul_le_mul_of_nonneg_left hexp1 hnn
    _ = 12 * x⁻¹ * Real.exp (-(5 / 6) * x) := by field_simp [ne_of_gt hx]

private lemma hasDerivAt_K0 {x : ℝ} (hx : 0 < x) : HasDerivAt K0 (Kp x) x := by
  have hs : Ioi (x / 2) ∈ nhds x := isOpen_Ioi.mem_nhds (show x / 2 < x by linarith)
  have hbound : Integrable (fun t : ℝ => Real.cosh t * Real.exp (-(x / 2) * Real.cosh t))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have h : Integrable (fun t : ℝ => Real.cosh t ^ 1 * Real.exp (-(x / 2) * Real.cosh t))
        (volume.restrict (Ioi (0 : ℝ))) :=
      integrableOn_cosh_pow_mul_exp (by linarith : 0 < x / 2) 1
    simpa only [pow_one] using h
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun y t => Real.exp (-y * Real.cosh t))
    (F' := fun y t => -Real.cosh t * Real.exp (-y * Real.cosh t))
    (bound := fun t => Real.cosh t * Real.exp (-(x / 2) * Real.cosh t))
    hs
    (Filter.Eventually.of_forall fun y => by fun_prop)
    (by
      have h : Integrable (fun t : ℝ => Real.cosh t ^ 0 * Real.exp (-x * Real.cosh t))
          (volume.restrict (Ioi (0 : ℝ))) :=
        integrableOn_cosh_pow_mul_exp hx 0
      simpa only [pow_zero, one_mul] using h)
    (by fun_prop)
    (by
      refine Filter.Eventually.of_forall (fun t y hy => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.cosh_pos t),
        abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.cosh_pos t))
      apply Real.exp_le_exp.mpr
      have hy' : x / 2 < y := hy
      have hc : 0 < Real.cosh t := Real.cosh_pos t
      nlinarith)
    hbound
    (Filter.Eventually.of_forall fun t y _ => by
      have hd := (((hasDerivAt_id y).neg).mul_const (Real.cosh t)).exp
      simpa [mul_comm, mul_left_comm] using hd)
  have heq : ∫ t in Ioi (0 : ℝ), -Real.cosh t * Real.exp (-x * Real.cosh t) = Kp x := by
    simp only [Kp, K1, neg_mul, integral_neg]
  rw [heq] at hmain
  exact hmain.2

private lemma hasDerivAt_K1 {x : ℝ} (hx : 0 < x) : HasDerivAt K1 (-K0 x - K1 x / x) x := by
  have hs : Ioi (x / 2) ∈ nhds x := isOpen_Ioi.mem_nhds (show x / 2 < x by linarith)
  have hbound : Integrable (fun t : ℝ => Real.cosh t ^ 2 * Real.exp (-(x / 2) * Real.cosh t))
      (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_cosh_pow_mul_exp (by linarith : 0 < x / 2) 2
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun y t => Real.cosh t * Real.exp (-y * Real.cosh t))
    (F' := fun y t => -(Real.cosh t ^ 2 * Real.exp (-y * Real.cosh t)))
    (bound := fun t => Real.cosh t ^ 2 * Real.exp (-(x / 2) * Real.cosh t))
    hs
    (Filter.Eventually.of_forall fun y => by fun_prop)
    (by
      have h : Integrable (fun t : ℝ => Real.cosh t ^ 1 * Real.exp (-x * Real.cosh t))
          (volume.restrict (Ioi (0 : ℝ))) :=
        integrableOn_cosh_pow_mul_exp hx 1
      simpa only [pow_one] using h)
    (by fun_prop)
    (by
      refine Filter.Eventually.of_forall (fun t y hy => ?_)
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (mul_pos (pow_pos (Real.cosh_pos t) 2) (Real.exp_pos _))]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Real.exp_le_exp.mpr
      have hy' : x / 2 < y := hy
      have hc : 0 < Real.cosh t := Real.cosh_pos t
      nlinarith)
    hbound
    (Filter.Eventually.of_forall fun t y _ => by
      have hlin : HasDerivAt (fun s : ℝ => -s * Real.cosh t) (-Real.cosh t) y := by
        simpa [mul_neg, neg_mul] using (hasDerivAt_id y).mul_const (-Real.cosh t)
      have hd := (hlin.exp).const_mul (Real.cosh t)
      have hval : Real.cosh t * (Real.exp (-y * Real.cosh t) * -Real.cosh t) =
          -(Real.cosh t ^ 2 * Real.exp (-y * Real.cosh t)) := by ring
      rwa [hval] at hd)
  have hibp : ∫ t in Ioi (0 : ℝ), Real.sinh t ^ 2 * Real.exp (-x * Real.cosh t) = K1 x / x := by
    let h : ℝ → ℝ := fun t => -(1 / x) * Real.sinh t * Real.exp (-x * Real.cosh t)
    have hdh : ∀ t ∈ Ici (0 : ℝ), HasDerivAt h
        (-(1 / x) * Real.cosh t * Real.exp (-x * Real.cosh t) +
          Real.sinh t ^ 2 * Real.exp (-x * Real.cosh t)) t := by
      intro t _
      have hd1 : HasDerivAt (fun s => -(1 / x) * Real.sinh s) (-(1 / x) * Real.cosh t) t :=
        (Real.hasDerivAt_sinh t).const_mul _
      have hd2 : HasDerivAt (fun s => Real.exp (-x * Real.cosh s))
          (Real.exp (-x * Real.cosh t) * (-x * Real.sinh t)) t :=
        ((Real.hasDerivAt_cosh t).const_mul (-x)).exp
      have hd := hd1.mul hd2
      have hval : -(1 / x) * Real.cosh t * Real.exp (-x * Real.cosh t) +
          -(1 / x) * Real.sinh t * (Real.exp (-x * Real.cosh t) * (-x * Real.sinh t)) =
          -(1 / x) * Real.cosh t * Real.exp (-x * Real.cosh t) +
            Real.sinh t ^ 2 * Real.exp (-x * Real.cosh t) := by
        field_simp [ne_of_gt hx]
      rwa [hval] at hd
    have hint1 : IntegrableOn (fun t : ℝ => -(1 / x) * Real.cosh t * Real.exp (-x * Real.cosh t))
        (Ioi 0) := by
      have h0 : IntegrableOn (fun t : ℝ => Real.cosh t * Real.exp (-x * Real.cosh t)) (Ioi 0) := by
        have h := integrableOn_cosh_pow_mul_exp hx 1
        simpa only [pow_one] using h
      have h1 : IntegrableOn (fun t : ℝ => -(1 / x) * (Real.cosh t * Real.exp (-x * Real.cosh t)))
          (Ioi 0) := h0.const_mul (-(1 / x))
      simpa only [mul_assoc] using h1
    have hint2 : IntegrableOn (fun t : ℝ => Real.sinh t ^ 2 * Real.exp (-x * Real.cosh t))
        (Ioi 0) := by
      refine (integrableOn_cosh_pow_mul_exp hx 2).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (Real.exp_pos _)))]
      have hsq : Real.sinh t ^ 2 ≤ Real.cosh t ^ 2 := by
        linarith [Real.cosh_sq t]
      exact mul_le_mul_of_nonneg_right hsq (le_of_lt (Real.exp_pos _))
    have htend : Tendsto h atTop (nhds 0) := by
      have hc : 0 < x / 12 := by linarith
      have ht0 : Tendsto (fun t : ℝ => (1 / x) * ((2 : ℝ) / (x / 12)) ^ 2 *
          Real.exp (-(1 : ℝ) * t)) atTop (nhds 0) := by
        have h1 := (Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 : ℝ) < 0) tendsto_id)).const_mul
          ((1 / x) * ((2 : ℝ) / (x / 12)) ^ 2)
        simpa [Function.comp_def] using h1
      refine squeeze_zero_norm' ?_ ht0
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs]
      simp only [h, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / x),
        abs_of_pos (Real.exp_pos _)]
      have hsinh : |Real.sinh t| ≤ Real.exp t := by
        rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr ht), Real.sinh_eq]
        have : 0 < Real.exp (-t) := Real.exp_pos (-t)
        have : 0 < Real.exp t := Real.exp_pos t
        linarith
      have hexp : Real.exp (-x * Real.cosh t) ≤ ((2 : ℝ) / (x / 12)) ^ 2 * Real.exp (-(2 : ℝ) * t) := by
        have h1 : Real.exp (-x * Real.cosh t) ≤ Real.exp (-(x / 12) * Real.exp t) := by
          apply Real.exp_le_exp.mpr
          have := cosh_ge_split t
          nlinarith
        exact le_trans h1 (exp_neg_mul_exp_le_pow hc 2 (by omega) t)
      calc 1 / x * |Real.sinh t| * Real.exp (-x * Real.cosh t)
          ≤ 1 / x * Real.exp t * (((2 : ℝ) / (x / 12)) ^ 2 * Real.exp (-(2 : ℝ) * t)) := by
            have h1 := mul_le_mul hsinh hexp (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 / x * (2 / (x / 12)) ^ 2 * Real.exp (-(1 : ℝ) * t) := by
            have : Real.exp t * Real.exp (-(2 : ℝ) * t) = Real.exp (-(1 : ℝ) * t) := by
              rw [← Real.exp_add]; congr 1; ring
            calc 1 / x * Real.exp t * ((2 / (x / 12)) ^ 2 * Real.exp (-(2 : ℝ) * t))
                = 1 / x * (2 / (x / 12)) ^ 2 * (Real.exp t * Real.exp (-(2 : ℝ) * t)) := by ring
              _ = 1 / x * (2 / (x / 12)) ^ 2 * Real.exp (-(1 : ℝ) * t) := by rw [this]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hdh (hint1.add hint2) htend
    have h0 : h 0 = 0 := by simp [h]
    rw [h0, sub_zero, integral_add hint1 hint2] at hftc
    have h1eq : ∫ t in Ioi (0 : ℝ), -(1 / x) * Real.cosh t * Real.exp (-x * Real.cosh t) =
        -(1 / x) * K1 x := by
      simp only [mul_assoc, integral_const_mul, K1]
    rw [h1eq] at hftc
    linarith [show (1 / x) * K1 x = K1 x / x by ring]
  have hval : ∫ t in Ioi (0 : ℝ), -(Real.cosh t ^ 2 * Real.exp (-x * Real.cosh t)) =
      -K0 x - K1 x / x := by
    rw [integral_neg]
    have hsplit : (fun t : ℝ => Real.cosh t ^ 2 * Real.exp (-x * Real.cosh t)) =
        fun t => Real.sinh t ^ 2 * Real.exp (-x * Real.cosh t) + Real.exp (-x * Real.cosh t) := by
      funext t
      rw [Real.cosh_sq]
      ring
    rw [hsplit]
    have hint_s : IntegrableOn (fun t : ℝ => Real.sinh t ^ 2 * Real.exp (-x * Real.cosh t)) (Ioi 0) := by
      refine (integrableOn_cosh_pow_mul_exp hx 2).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (Real.exp_pos _)))]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.cosh_sq t]) (le_of_lt (Real.exp_pos _))
    have hint_0 : IntegrableOn (fun t : ℝ => Real.exp (-x * Real.cosh t)) (Ioi 0) := by
      simpa using integrableOn_cosh_pow_mul_exp hx 0
    rw [integral_add hint_s hint_0, hibp]
    change -(K1 x / x + K0 x) = -K0 x - K1 x / x
    ring
  rw [hval] at hmain
  exact hmain.2

private lemma hasDerivAt_Kp {x : ℝ} (hx : 0 < x) : HasDerivAt Kp (K0 x - Kp x / x) x := by
  have hd := (hasDerivAt_K1 hx).neg
  have hval : -(-K0 x - K1 x / x) = K0 x - Kp x / x := by
    simp only [Kp]; ring
  rwa [hval] at hd

private noncomputable def term (m a b : ℕ) (x : ℝ) : ℝ :=
  x ^ m * I0 x ^ (2 - a) * I1 x ^ a * K0 x ^ (3 - b) * Kp x ^ b

private noncomputable def F (x : ℝ) : ℝ :=
  8 * term 2 0 0 x - 12 * term 3 0 1 x - 8 * term 3 1 0 x -
  52 * term 4 0 0 x + 12 * term 4 0 2 x + 24 * term 4 1 1 x + 4 * term 4 2 0 x +
  27 * term 5 0 1 x - 6 * term 5 0 3 x + 18 * term 5 1 0 x -
  36 * term 5 1 2 x - 18 * term 5 2 1 x + 24 * term 5 2 3 x

private noncomputable def dterm (m a b : ℕ) (x i0 i1 k0 kp : ℝ) : ℝ :=
  (m : ℝ) * x ^ (m - 1) * i0 ^ (2 - a) * i1 ^ a * k0 ^ (3 - b) * kp ^ b +
  x ^ m * (((2 - a : ℕ) : ℝ) * i0 ^ (2 - a - 1) * i1) * i1 ^ a * k0 ^ (3 - b) * kp ^ b +
  x ^ m * i0 ^ (2 - a) * ((a : ℝ) * i1 ^ (a - 1) * (i0 - i1 / x)) * k0 ^ (3 - b) * kp ^ b +
  x ^ m * i0 ^ (2 - a) * i1 ^ a * (((3 - b : ℕ) : ℝ) * k0 ^ (3 - b - 1) * kp) * kp ^ b +
  x ^ m * i0 ^ (2 - a) * i1 ^ a * k0 ^ (3 - b) * ((b : ℝ) * kp ^ (b - 1) * (k0 - kp / x))

private lemma hasDerivAt_term (m a b : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (term m a b) (dterm m a b x (I0 x) (I1 x) (K0 x) (Kp x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ m) ((m : ℝ) * x ^ (m - 1)) x := hasDerivAt_pow m x
  have h2 : HasDerivAt (fun y : ℝ => I0 y ^ (2 - a)) (((2 - a : ℕ) : ℝ) * I0 x ^ (2 - a - 1) * I1 x) x :=
    (hasDerivAt_I0 x).pow (2 - a)
  have h3 : HasDerivAt (fun y : ℝ => I1 y ^ a) ((a : ℝ) * I1 x ^ (a - 1) * (I0 x - I1 x / x)) x :=
    (hasDerivAt_I1 (ne_of_gt hx)).pow a
  have h4 : HasDerivAt (fun y : ℝ => K0 y ^ (3 - b)) (((3 - b : ℕ) : ℝ) * K0 x ^ (3 - b - 1) * Kp x) x :=
    (hasDerivAt_K0 hx).pow (3 - b)
  have h5 : HasDerivAt (fun y : ℝ => Kp y ^ b) ((b : ℝ) * Kp x ^ (b - 1) * (K0 x - Kp x / x)) x :=
    (hasDerivAt_Kp hx).pow b
  have hd := (((h1.mul h2).mul h3).mul h4).mul h5
  dsimp only [Pi.mul_apply] at hd
  have hval :
      (((((m : ℝ) * x ^ (m - 1) * I0 x ^ (2 - a) +
          x ^ m * (((2 - a : ℕ) : ℝ) * I0 x ^ (2 - a - 1) * I1 x)) * I1 x ^ a +
        x ^ m * I0 x ^ (2 - a) * ((a : ℝ) * I1 x ^ (a - 1) * (I0 x - I1 x / x))) * K0 x ^ (3 - b) +
      x ^ m * I0 x ^ (2 - a) * I1 x ^ a * (((3 - b : ℕ) : ℝ) * K0 x ^ (3 - b - 1) * Kp x)) * Kp x ^ b +
    x ^ m * I0 x ^ (2 - a) * I1 x ^ a * K0 x ^ (3 - b) *
      ((b : ℝ) * Kp x ^ (b - 1) * (K0 x - Kp x / x))) =
      dterm m a b x (I0 x) (I1 x) (K0 x) (Kp x) := by
    simp only [dterm]
    ring
  rw [hval] at hd
  exact hd

private lemma dF_alg (x i0 i1 k0 kp : ℝ) (hx : x ≠ 0) :
    8 * dterm 2 0 0 x i0 i1 k0 kp - 12 * dterm 3 0 1 x i0 i1 k0 kp -
    8 * dterm 3 1 0 x i0 i1 k0 kp - 52 * dterm 4 0 0 x i0 i1 k0 kp +
    12 * dterm 4 0 2 x i0 i1 k0 kp + 24 * dterm 4 1 1 x i0 i1 k0 kp +
    4 * dterm 4 2 0 x i0 i1 k0 kp + 27 * dterm 5 0 1 x i0 i1 k0 kp -
    6 * dterm 5 0 3 x i0 i1 k0 kp + 18 * dterm 5 1 0 x i0 i1 k0 kp -
    36 * dterm 5 1 2 x i0 i1 k0 kp - 18 * dterm 5 2 1 x i0 i1 k0 kp +
    24 * dterm 5 2 3 x i0 i1 k0 kp =
    (45 * x ^ 5 - 228 * x ^ 3 + 16 * x) * i0 ^ 2 * k0 ^ 3 := by
  simp only [dterm]
  norm_num
  field_simp [hx]
  ring

private lemma hasDerivAt_F {x : ℝ} (hx : 0 < x) :
    HasDerivAt F ((45 * x ^ 5 - 228 * x ^ 3 + 16 * x) * I0 x ^ 2 * K0 x ^ 3) x := by
  have hd := (((((((((((((hasDerivAt_term 2 0 0 hx).const_mul 8).sub
    ((hasDerivAt_term 3 0 1 hx).const_mul 12)).sub
    ((hasDerivAt_term 3 1 0 hx).const_mul 8)).sub
    ((hasDerivAt_term 4 0 0 hx).const_mul 52)).add
    ((hasDerivAt_term 4 0 2 hx).const_mul 12)).add
    ((hasDerivAt_term 4 1 1 hx).const_mul 24)).add
    ((hasDerivAt_term 4 2 0 hx).const_mul 4)).add
    ((hasDerivAt_term 5 0 1 hx).const_mul 27)).sub
    ((hasDerivAt_term 5 0 3 hx).const_mul 6)).add
    ((hasDerivAt_term 5 1 0 hx).const_mul 18)).sub
    ((hasDerivAt_term 5 1 2 hx).const_mul 36)).sub
    ((hasDerivAt_term 5 2 1 hx).const_mul 18)).add
    ((hasDerivAt_term 5 2 3 hx).const_mul 24)
  rw [dF_alg x (I0 x) (I1 x) (K0 x) (Kp x) (ne_of_gt hx)] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
    simp only [F, Pi.add_apply, Pi.sub_apply])

private lemma tendsto_term_zero {m a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 3) (hm : b + 2 ≤ m) :
    Tendsto (term m a b) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  let C : ℝ := Real.exp 1 ^ 2 * (2 * (6 : ℝ) ^ (1 / 2 : ℝ)) ^ (3 - b) * (12 : ℝ) ^ b
  have htend0 : Tendsto (fun x : ℝ => C * x ^ (1 / 2 : ℝ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (1 / 2 : ℝ)) (nhdsWithin 0 (Ioi 0)) (nhds ((0 : ℝ) ^ (1 / 2 : ℝ))) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have h0 : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    rw [h0] at h1
    simpa using h1.const_mul C
  refine squeeze_zero_norm' ?_ htend0
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := le_of_lt hx.2
  rw [Real.norm_eq_abs]
  simp only [term, abs_mul, abs_pow, abs_of_pos hx0,
    abs_of_nonneg (I0_nonneg (le_of_lt hx0)), abs_of_nonneg (I1_nonneg (le_of_lt hx0)),
    abs_of_nonneg (K0_nonneg x)]
  have hI0 : I0 x ≤ Real.exp 1 := le_trans (I0_le_exp (le_of_lt hx0)) (Real.exp_le_exp.mpr hx1)
  have hI1 : I1 x ≤ Real.exp 1 := le_trans (I1_le_exp (le_of_lt hx0)) (Real.exp_le_exp.mpr hx1)
  have hK0 : K0 x ≤ (2 * (6 : ℝ) ^ (1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) := by
    have h1 := K0_le hx0
    have hexp : Real.exp (-(5 / 6) * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hdiv : (x / 6) ^ (-(1 / 2 : ℝ)) = (6 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
      rw [Real.div_rpow (le_of_lt hx0) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6),
        div_inv_eq_mul, mul_comm]
    rw [hdiv] at h1
    have hnn : 0 ≤ 2 * ((6 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) := by positivity
    calc K0 x ≤ 2 * ((6 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) * Real.exp (-(5 / 6) * x) := h1
      _ ≤ 2 * ((6 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) * 1 := mul_le_mul_of_nonneg_left hexp hnn
      _ = 2 * (6 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by ring
  have hKp : |Kp x| ≤ 12 * x⁻¹ := by
    rw [Kp, abs_neg, abs_of_nonneg (K1_nonneg x)]
    have h1 := K1_le hx0
    have hexp : Real.exp (-(5 / 6) * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc K1 x ≤ 12 * x⁻¹ * Real.exp (-(5 / 6) * x) := h1
      _ ≤ 12 * x⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 12 * x⁻¹ := mul_one _
  have hI0nn : 0 ≤ I0 x := I0_nonneg (le_of_lt hx0)
  have hI1nn : 0 ≤ I1 x := I1_nonneg (le_of_lt hx0)
  have hK0nn : 0 ≤ K0 x := K0_nonneg x
  have hI_prod : I0 x ^ (2 - a) * I1 x ^ a ≤ Real.exp 1 ^ 2 := by
    calc I0 x ^ (2 - a) * I1 x ^ a
        ≤ Real.exp 1 ^ (2 - a) * Real.exp 1 ^ a :=
          mul_le_mul (pow_le_pow_left₀ hI0nn hI0 _)
            (pow_le_pow_left₀ hI1nn hI1 _) (by positivity) (by positivity)
      _ = Real.exp 1 ^ (2 - a + a) := (pow_add _ _ _).symm
      _ = Real.exp 1 ^ 2 := by rw [Nat.sub_add_cancel ha]
  have hK0_pow : K0 x ^ (3 - b) ≤
      (2 * (6 : ℝ) ^ (1 / 2 : ℝ)) ^ (3 - b) * (x ^ (-(1 / 2 : ℝ))) ^ (3 - b) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hK0nn hK0 _
  have hKp_pow : |Kp x| ^ b ≤ (12 : ℝ) ^ b * (x⁻¹) ^ b := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hKp _
  have hx_pow : x ^ m * (x ^ (-(1 / 2 : ℝ))) ^ (3 - b) * (x⁻¹) ^ b ≤ x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast x m, ← Real.rpow_natCast (x ^ (-(1 / 2 : ℝ))) (3 - b),
      ← Real.rpow_mul (le_of_lt hx0), ← Real.rpow_neg_one x, ← Real.rpow_natCast (x ^ (-1 : ℝ)) b,
      ← Real.rpow_mul (le_of_lt hx0), ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    refine Real.rpow_le_rpow_of_exponent_ge hx0 hx1 ?_
    have hmb : ((b : ℝ) + 2) ≤ (m : ℝ) := by exact_mod_cast hm
    have hb3 : (b : ℝ) ≤ 3 := by exact_mod_cast hb
    have hsub : ((3 - b : ℕ) : ℝ) = 3 - (b : ℝ) := by rw [Nat.cast_sub hb]; norm_num
    rw [hsub]
    linarith
  calc x ^ m * I0 x ^ (2 - a) * I1 x ^ a * K0 x ^ (3 - b) * |Kp x| ^ b
      = (I0 x ^ (2 - a) * I1 x ^ a) * (x ^ m * K0 x ^ (3 - b) * |Kp x| ^ b) := by ring
    _ ≤ Real.exp 1 ^ 2 * (x ^ m * ((2 * (6 : ℝ) ^ (1 / 2 : ℝ)) ^ (3 - b) *
          (x ^ (-(1 / 2 : ℝ))) ^ (3 - b)) * ((12 : ℝ) ^ b * (x⁻¹) ^ b)) := by
        apply mul_le_mul hI_prod _ (by positivity) (by positivity)
        apply mul_le_mul _ hKp_pow (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hK0_pow (by positivity)
    _ = C * (x ^ m * (x ^ (-(1 / 2 : ℝ))) ^ (3 - b) * (x⁻¹) ^ b) := by simp only [C]; ring
    _ ≤ C * x ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hx_pow (by positivity)

private lemma tendsto_term_atTop {m a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 3) :
    Tendsto (term m a b) atTop (nhds 0) := by
  let C : ℝ := (2 * (6 : ℝ) ^ (1 / 2 : ℝ)) ^ (3 - b) * (12 : ℝ) ^ b
  have htend0 : Tendsto (fun x : ℝ => C * (x ^ m * Real.exp (-(1 / 2 : ℝ) * x))) atTop (nhds 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) tendsto_id)
    have hfun : (fun x : ℝ => C * (x ^ m * Real.exp (-(1 / 2 : ℝ) * x))) =
        fun x : ℝ => C * ((2 : ℝ) ^ m * (((1 / 2 : ℝ) * x) ^ m * Real.exp (-((1 / 2 : ℝ) * x)))) := by
      funext x
      have hxpow : x ^ m = (2 : ℝ) ^ m * ((1 / 2 : ℝ) * x) ^ m := by
        rw [← mul_pow]; congr 1; ring
      rw [hxpow, neg_mul]
      ring
    rw [hfun]
    have h3 := (h1.const_mul ((2 : ℝ) ^ m)).const_mul C
    simpa [Function.comp_def] using h3
  refine squeeze_zero_norm' ?_ htend0
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx0 : 0 < x := by linarith
  have hI0nn : 0 ≤ I0 x := I0_nonneg (le_of_lt hx0)
  have hI1nn : 0 ≤ I1 x := I1_nonneg (le_of_lt hx0)
  have hK0nn : 0 ≤ K0 x := K0_nonneg x
  rw [Real.norm_eq_abs]
  simp only [term, abs_mul, abs_pow, abs_of_pos hx0,
    abs_of_nonneg hI0nn, abs_of_nonneg hI1nn, abs_of_nonneg hK0nn]
  have hK0 : K0 x ≤ (2 * (6 : ℝ) ^ (1 / 2 : ℝ)) * Real.exp (-(5 / 6) * x) := by
    have h1 := K0_le hx0
    have hdiv : (x / 6) ^ (-(1 / 2 : ℝ)) = (6 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
      rw [Real.div_rpow (le_of_lt hx0) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6),
        div_inv_eq_mul, mul_comm]
    rw [hdiv] at h1
    have hxpow : x ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
    calc K0 x ≤ 2 * ((6 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) * Real.exp (-(5 / 6) * x) := h1
      _ ≤ 2 * ((6 : ℝ) ^ (1 / 2 : ℝ) * 1) * Real.exp (-(5 / 6) * x) := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxpow (by positivity)) (by norm_num)
      _ = 2 * (6 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(5 / 6) * x) := by ring
  have hKp : |Kp x| ≤ 12 * Real.exp (-(5 / 6) * x) := by
    rw [Kp, abs_neg, abs_of_nonneg (K1_nonneg x)]
    have h1 := K1_le hx0
    have hinv : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
    calc K1 x ≤ 12 * x⁻¹ * Real.exp (-(5 / 6) * x) := h1
      _ ≤ 12 * 1 * Real.exp (-(5 / 6) * x) := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
        linarith
      _ = 12 * Real.exp (-(5 / 6) * x) := by ring
  have hI_prod : I0 x ^ (2 - a) * I1 x ^ a ≤ Real.exp (2 * x) := by
    calc I0 x ^ (2 - a) * I1 x ^ a
        ≤ Real.exp x ^ (2 - a) * Real.exp x ^ a :=
          mul_le_mul (pow_le_pow_left₀ hI0nn (I0_le_exp (le_of_lt hx0)) _)
            (pow_le_pow_left₀ hI1nn (I1_le_exp (le_of_lt hx0)) _)
            (by positivity) (by positivity)
      _ = Real.exp x ^ (2 - a + a) := (pow_add _ _ _).symm
      _ = Real.exp x ^ 2 := by rw [Nat.sub_add_cancel ha]
      _ = Real.exp (2 * x) := by rw [← Real.exp_nat_mul]; norm_num
  have hK_prod : K0 x ^ (3 - b) * |Kp x| ^ b ≤ C * Real.exp (-(5 / 2 : ℝ) * x) := by
    calc K0 x ^ (3 - b) * |Kp x| ^ b
        ≤ (2 * (6 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(5 / 6) * x)) ^ (3 - b) *
            (12 * Real.exp (-(5 / 6) * x)) ^ b :=
          mul_le_mul (pow_le_pow_left₀ hK0nn hK0 _)
            (pow_le_pow_left₀ (abs_nonneg _) hKp _) (by positivity) (by positivity)
      _ = C * (Real.exp (-(5 / 6) * x) ^ (3 - b) * Real.exp (-(5 / 6) * x) ^ b) := by
          rw [mul_pow, mul_pow]; simp only [C]; ring
      _ = C * Real.exp (-(5 / 6) * x) ^ 3 := by
          rw [← pow_add, Nat.sub_add_cancel hb]
      _ = C * Real.exp (-(5 / 2 : ℝ) * x) := by
          rw [← Real.exp_nat_mul]; congr 2; norm_num; ring
  calc x ^ m * I0 x ^ (2 - a) * I1 x ^ a * K0 x ^ (3 - b) * |Kp x| ^ b
      = x ^ m * (I0 x ^ (2 - a) * I1 x ^ a) * (K0 x ^ (3 - b) * |Kp x| ^ b) := by ring
    _ ≤ x ^ m * Real.exp (2 * x) * (C * Real.exp (-(5 / 2 : ℝ) * x)) := by
        apply mul_le_mul _ hK_prod (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hI_prod (by positivity)
    _ = C * (x ^ m * Real.exp (-(1 / 2 : ℝ) * x)) := by
        have : Real.exp (2 * x) * Real.exp (-(5 / 2 : ℝ) * x) = Real.exp (-(1 / 2 : ℝ) * x) := by
          rw [← Real.exp_add]; congr 1; ring
        calc x ^ m * Real.exp (2 * x) * (C * Real.exp (-(5 / 2 : ℝ) * x))
            = C * (x ^ m * (Real.exp (2 * x) * Real.exp (-(5 / 2 : ℝ) * x))) := by ring
          _ = C * (x ^ m * Real.exp (-(1 / 2 : ℝ) * x)) := by rw [this]

private lemma integrableOn_t5 (k : ℕ) (hk : 1 ≤ k) :
    IntegrableOn (fun x : ℝ => x ^ k * I0 x ^ 2 * K0 x ^ 3) (Ioi 0) := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ k * I0 x ^ 2 * K0 x ^ 3) (Ioi 0) := by
    have hI : ContinuousOn I0 (Ioi 0) := fun x _ => (hasDerivAt_I0 x).continuousAt.continuousWithinAt
    have hK : ContinuousOn K0 (Ioi 0) := fun x hx => (hasDerivAt_K0 hx).continuousAt.continuousWithinAt
    exact ((continuousOn_id.pow k).mul (hI.pow 2)).mul (hK.pow 3)
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x ^ k * I0 x ^ 2 * K0 x ^ 3)
      (volume.restrict (Ioi (0 : ℝ))) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · let C₁ : ℝ := Real.exp 1 ^ 2 * (2 * (6 : ℝ) ^ (1 / 2 : ℝ)) ^ 3
    have hrpow : IntegrableOn (fun x : ℝ => C₁ * x ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by norm_num : -(1 : ℝ) < -(1 / 2))).1).const_mul C₁
    refine hrpow.mono' (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hI0nn : 0 ≤ I0 x := I0_nonneg (le_of_lt hx0)
    have hK0nn : 0 ≤ K0 x := K0_nonneg x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ x ^ k * I0 x ^ 2 * K0 x ^ 3)]
    have hI0 : I0 x ≤ Real.exp 1 := le_trans (I0_le_exp (le_of_lt hx0)) (Real.exp_le_exp.mpr hx1)
    have hK0 : K0 x ≤ (2 * (6 : ℝ) ^ (1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) := by
      have h1 := K0_le hx0
      have hexp : Real.exp (-(5 / 6) * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hdiv : (x / 6) ^ (-(1 / 2 : ℝ)) = (6 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
        rw [Real.div_rpow (le_of_lt hx0) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6),
          div_inv_eq_mul, mul_comm]
      rw [hdiv] at h1
      calc K0 x ≤ 2 * ((6 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) * Real.exp (-(5 / 6) * x) := h1
        _ ≤ 2 * ((6 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 2 * (6 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by ring
    have hxpow : x ^ k * (x ^ (-(1 / 2 : ℝ))) ^ 3 ≤ x ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast x k, ← Real.rpow_natCast (x ^ (-(1 / 2 : ℝ))) 3,
        ← Real.rpow_mul (le_of_lt hx0), ← Real.rpow_add hx0]
      refine Real.rpow_le_rpow_of_exponent_ge hx0 hx1 ?_
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      norm_num
      linarith
    calc x ^ k * I0 x ^ 2 * K0 x ^ 3
        ≤ x ^ k * Real.exp 1 ^ 2 * ((2 * (6 : ℝ) ^ (1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ))) ^ 3 := by
          apply mul_le_mul _ (pow_le_pow_left₀ hK0nn hK0 3) (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hI0nn hI0 2) (by positivity)
      _ = C₁ * (x ^ k * (x ^ (-(1 / 2 : ℝ))) ^ 3) := by rw [mul_pow]; simp only [C₁]; ring
      _ ≤ C₁ * x ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hxpow (by positivity)
  · let C₂ : ℝ := (2 * (6 : ℝ) ^ (1 / 2 : ℝ)) ^ 3 * ((4 * (k : ℝ)) ^ k)
    have hexp_int : IntegrableOn (fun x : ℝ => C₂ * Real.exp (-(1 / 4 : ℝ) * x)) (Ioi 1) :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 4 : ℝ) < 0) 1).const_mul C₂
    refine hexp_int.mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx1
    have hx1' : (1 : ℝ) ≤ x := le_of_lt hx1
    have hx0 : 0 < x := by linarith
    have hI0nn : 0 ≤ I0 x := I0_nonneg (le_of_lt hx0)
    have hK0nn : 0 ≤ K0 x := K0_nonneg x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ x ^ k * I0 x ^ 2 * K0 x ^ 3)]
    have hK0 : K0 x ≤ (2 * (6 : ℝ) ^ (1 / 2 : ℝ)) * Real.exp (-(5 / 6) * x) := by
      have h1 := K0_le hx0
      have hdiv : (x / 6) ^ (-(1 / 2 : ℝ)) = (6 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
        rw [Real.div_rpow (le_of_lt hx0) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6),
          div_inv_eq_mul, mul_comm]
      rw [hdiv] at h1
      have hxpow : x ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1' (by norm_num)
      calc K0 x ≤ 2 * ((6 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) * Real.exp (-(5 / 6) * x) := h1
        _ ≤ 2 * ((6 : ℝ) ^ (1 / 2 : ℝ) * 1) * Real.exp (-(5 / 6) * x) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxpow (by positivity)) (by norm_num)
        _ = 2 * (6 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(5 / 6) * x) := by ring
    have hxk : x ^ k ≤ (4 * (k : ℝ)) ^ k * Real.exp ((1 / 4 : ℝ) * x) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hle : x / (4 * (k : ℝ)) ≤ Real.exp (x / (4 * (k : ℝ))) :=
        le_trans (by linarith) (Real.add_one_le_exp _)
      have hpow : (x / (4 * (k : ℝ))) ^ k ≤ Real.exp ((1 / 4 : ℝ) * x) := by
        calc (x / (4 * (k : ℝ))) ^ k
            ≤ Real.exp (x / (4 * (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hle k
          _ = Real.exp ((k : ℝ) * (x / (4 * (k : ℝ)))) := (Real.exp_nat_mul _ k).symm
          _ = Real.exp ((1 / 4 : ℝ) * x) := by congr 1; field_simp [ne_of_gt hk_pos]
      rw [div_pow] at hpow
      exact (div_le_iff₀ (pow_pos (by positivity) k)).mp hpow |>.trans_eq (mul_comm _ _)
    calc x ^ k * I0 x ^ 2 * K0 x ^ 3
        ≤ ((4 * (k : ℝ)) ^ k * Real.exp ((1 / 4 : ℝ) * x)) * Real.exp x ^ 2 *
            ((2 * (6 : ℝ) ^ (1 / 2 : ℝ)) * Real.exp (-(5 / 6) * x)) ^ 3 := by
          apply mul_le_mul _ (pow_le_pow_left₀ hK0nn hK0 3) (by positivity) (by positivity)
          exact mul_le_mul hxk (pow_le_pow_left₀ hI0nn (I0_le_exp (le_of_lt hx0)) 2)
            (by positivity) (by positivity)
      _ = C₂ * (Real.exp ((1 / 4 : ℝ) * x) * Real.exp x ^ 2 * Real.exp (-(5 / 6) * x) ^ 3) := by
          rw [mul_pow]; simp only [C₂]; ring
      _ = C₂ * Real.exp (-(1 / 4 : ℝ) * x) := by
          rw [← Real.exp_nat_mul x 2, ← Real.exp_nat_mul _ 3, ← Real.exp_add, ← Real.exp_add]
          congr 2; norm_num; ring

private lemma tendsto_F_zero : Tendsto F (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  unfold F
  have h := (((((((((((((tendsto_term_zero (m := 2) (a := 0) (b := 0) (by omega) (by omega) (by omega)).const_mul 8).sub
    ((tendsto_term_zero (m := 3) (a := 0) (b := 1) (by omega) (by omega) (by omega)).const_mul 12)).sub
    ((tendsto_term_zero (m := 3) (a := 1) (b := 0) (by omega) (by omega) (by omega)).const_mul 8)).sub
    ((tendsto_term_zero (m := 4) (a := 0) (b := 0) (by omega) (by omega) (by omega)).const_mul 52)).add
    ((tendsto_term_zero (m := 4) (a := 0) (b := 2) (by omega) (by omega) (by omega)).const_mul 12)).add
    ((tendsto_term_zero (m := 4) (a := 1) (b := 1) (by omega) (by omega) (by omega)).const_mul 24)).add
    ((tendsto_term_zero (m := 4) (a := 2) (b := 0) (by omega) (by omega) (by omega)).const_mul 4)).add
    ((tendsto_term_zero (m := 5) (a := 0) (b := 1) (by omega) (by omega) (by omega)).const_mul 27)).sub
    ((tendsto_term_zero (m := 5) (a := 0) (b := 3) (by omega) (by omega) (by omega)).const_mul 6)).add
    ((tendsto_term_zero (m := 5) (a := 1) (b := 0) (by omega) (by omega) (by omega)).const_mul 18)).sub
    ((tendsto_term_zero (m := 5) (a := 1) (b := 2) (by omega) (by omega) (by omega)).const_mul 36)).sub
    ((tendsto_term_zero (m := 5) (a := 2) (b := 1) (by omega) (by omega) (by omega)).const_mul 18)).add
    ((tendsto_term_zero (m := 5) (a := 2) (b := 3) (by omega) (by omega) (by omega)).const_mul 24)
  simpa using h

private lemma tendsto_F_atTop : Tendsto F atTop (nhds 0) := by
  unfold F
  have h := (((((((((((((tendsto_term_atTop (m := 2) (a := 0) (b := 0) (by omega) (by omega)).const_mul 8).sub
    ((tendsto_term_atTop (m := 3) (a := 0) (b := 1) (by omega) (by omega)).const_mul 12)).sub
    ((tendsto_term_atTop (m := 3) (a := 1) (b := 0) (by omega) (by omega)).const_mul 8)).sub
    ((tendsto_term_atTop (m := 4) (a := 0) (b := 0) (by omega) (by omega)).const_mul 52)).add
    ((tendsto_term_atTop (m := 4) (a := 0) (b := 2) (by omega) (by omega)).const_mul 12)).add
    ((tendsto_term_atTop (m := 4) (a := 1) (b := 1) (by omega) (by omega)).const_mul 24)).add
    ((tendsto_term_atTop (m := 4) (a := 2) (b := 0) (by omega) (by omega)).const_mul 4)).add
    ((tendsto_term_atTop (m := 5) (a := 0) (b := 1) (by omega) (by omega)).const_mul 27)).sub
    ((tendsto_term_atTop (m := 5) (a := 0) (b := 3) (by omega) (by omega)).const_mul 6)).add
    ((tendsto_term_atTop (m := 5) (a := 1) (b := 0) (by omega) (by omega)).const_mul 18)).sub
    ((tendsto_term_atTop (m := 5) (a := 1) (b := 2) (by omega) (by omega)).const_mul 36)).sub
    ((tendsto_term_atTop (m := 5) (a := 2) (b := 1) (by omega) (by omega)).const_mul 18)).add
    ((tendsto_term_atTop (m := 5) (a := 2) (b := 3) (by omega) (by omega)).const_mul 24)
  simpa using h

private lemma main_proof : t5 5 = 76 / 15 * t5 3 - 16 / 45 * t5 1 := by
  let F0 : ℝ → ℝ := fun x => if x = 0 then 0 else F x
  have hcont0 : ContinuousWithinAt F0 (Ici 0) 0 := by
    rw [ContinuousWithinAt, show F0 0 = 0 by simp [F0]]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hF⟩ := Metric.tendsto_nhdsWithin_nhds.mp tendsto_F_zero ε hε
    refine ⟨δ, hδ, fun x hx hdist => ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simpa [F0] using hε
    · have hgt : x ∈ Ioi (0 : ℝ) := lt_of_le_of_ne hx (Ne.symm hx0)
      simpa [F0, hx0] using hF hgt hdist
  have hderiv0 : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt F0 ((45 * x ^ 5 - 228 * x ^ 3 + 16 * x) * I0 x ^ 2 * K0 x ^ 3) x := by
    intro x hx
    have hev : F0 =ᶠ[nhds x] F := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      have hy' : 0 < y := hy
      simp [F0, ne_of_gt hy']
    exact (hasDerivAt_F hx).congr_of_eventuallyEq hev
  have htend_top : Tendsto F0 atTop (nhds 0) := by
    refine tendsto_F_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [F0, ne_of_gt hx]
  have hint5 : IntegrableOn (fun x : ℝ => 45 * (x ^ 5 * I0 x ^ 2 * K0 x ^ 3)) (Ioi 0) :=
    (integrableOn_t5 5 (by omega)).const_mul 45
  have hint3 : IntegrableOn (fun x : ℝ => 228 * (x ^ 3 * I0 x ^ 2 * K0 x ^ 3)) (Ioi 0) :=
    (integrableOn_t5 3 (by omega)).const_mul 228
  have hint1 : IntegrableOn (fun x : ℝ => 16 * (x ^ 1 * I0 x ^ 2 * K0 x ^ 3)) (Ioi 0) :=
    (integrableOn_t5 1 (by omega)).const_mul 16
  have hint53 : IntegrableOn (fun x : ℝ =>
      45 * (x ^ 5 * I0 x ^ 2 * K0 x ^ 3) - 228 * (x ^ 3 * I0 x ^ 2 * K0 x ^ 3)) (Ioi 0) :=
    hint5.sub hint3
  have hfun_eq : (fun x : ℝ => (45 * x ^ 5 - 228 * x ^ 3 + 16 * x) * I0 x ^ 2 * K0 x ^ 3) =
      fun x => (45 * (x ^ 5 * I0 x ^ 2 * K0 x ^ 3) - 228 * (x ^ 3 * I0 x ^ 2 * K0 x ^ 3)) +
        16 * (x ^ 1 * I0 x ^ 2 * K0 x ^ 3) := by
    funext x; ring
  have hintF' : IntegrableOn (fun x : ℝ => (45 * x ^ 5 - 228 * x ^ 3 + 16 * x) * I0 x ^ 2 * K0 x ^ 3)
      (Ioi 0) := by
    rw [hfun_eq]
    exact hint53.add hint1
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv0 hintF' htend_top
  rw [hfun_eq] at hftc
  rw [integral_add hint53 hint1, integral_sub hint5 hint3,
    integral_const_mul, integral_const_mul, integral_const_mul] at hftc
  simp only [F0, ↓reduceIte, sub_zero] at hftc
  unfold t5
  linarith

end OMA.S_oeis_a273991.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a273991.main :=
  OMA.S_oeis_a273991.Proof.main_proof
