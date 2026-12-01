import OMAReductions.R_mo_324865_R1
import Mathlib

/-!
# mo-324865.R1.H2: the q-factorial never equals -1 at a root of unity of order dividing its degree

Let `z` be a root of unity of order `m` with `m ∣ n(n-1)/2`, and `P(z) = ∏_{i<n} (1 + z + ... + z^i)`.
* `n = 1`: the product is `1`.
* `m = 1`: the product is `n!`, a natural number.
* `2 ≤ m ≤ n`: the factor `1 + z + ... + z^(m-1)` vanishes.
* `m > n` (forces `n ≥ 3`, `m ≥ 4`): if `P(z) = -1`, the cyclotomic polynomial `Φ_m`, the minimal
  polynomial of `z` over `ℚ`, divides `P + 1`, so also `P(ζ) = -1` for `ζ = exp(2πi/m)`. There
  `|1 + ... + ζ^(k-1)| = sin(πk/m)/sin(π/m) ≥ 1` for `1 ≤ k < m`, and the factor `1 + ζ` has
  norm `2cos(π/m) > 1`, so `|P(ζ)| > 1`, a contradiction.
This is the argument sketched in the docstring of the reduction file reductions/mo-324865.R1.lean.
-/
open Polynomial Finset

namespace OMAmo324865H2

lemma norm_pow_sub_one (m k : ℕ) :
    ‖Complex.exp (2 * ↑Real.pi * Complex.I / ↑m) ^ k - 1‖ =
      2 * |Real.sin (Real.pi * k / m)| := by
  rw [← Complex.exp_nat_mul]
  have h : (k:ℂ) * (2 * ↑Real.pi * Complex.I / ↑m) = Complex.I * ↑(2 * Real.pi * k / m) := by
    push_cast; ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  congr 1
  · norm_num
  · congr 2; ring

lemma sin_lb (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) :
    Real.sin (Real.pi / m) ≤ Real.sin (Real.pi * k / m) := by
  have hm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpi := Real.pi_pos
  have key : ∀ j : ℕ, 1 ≤ j → 2 * j ≤ m →
      Real.sin (Real.pi / m) ≤ Real.sin (Real.pi * j / m) := by
    intro j hj1 hj2
    have hj1' : (1:ℝ) ≤ j := by exact_mod_cast hj1
    have hj2' : 2 * (j:ℝ) ≤ m := by exact_mod_cast hj2
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have : 0 ≤ Real.pi / m := by positivity
      linarith
    · rw [div_le_iff₀ hm]; nlinarith
    · apply div_le_div_of_nonneg_right _ hm.le; nlinarith
  by_cases h : 2 * k ≤ m
  · exact key k hk1 h
  · have e : Real.pi * k / m = Real.pi - Real.pi * ((m - k : ℕ) : ℝ) / m := by
      rw [Nat.cast_sub hkm.le]; field_simp; ring
    rw [e, Real.sin_pi_sub]
    exact key (m - k) (by omega) (by omega)


lemma sin_pos' (m : ℕ) (hm : 2 ≤ m) : 0 < Real.sin (Real.pi / m) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]

lemma factor_eq (m k : ℕ) :
    ‖∑ j ∈ range k, Complex.exp (2 * ↑Real.pi * Complex.I / ↑m) ^ j‖ *
      (2 * |Real.sin (Real.pi / m)|) = 2 * |Real.sin (Real.pi * k / m)| := by
  have h := geom_sum_mul (Complex.exp (2 * ↑Real.pi * Complex.I / ↑m)) k
  have h1 := norm_pow_sub_one m 1
  rw [pow_one, Nat.cast_one, mul_one] at h1
  rw [← h1, ← norm_mul, h, norm_pow_sub_one]

lemma factor_ge (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) :
    1 ≤ ‖∑ j ∈ range k, Complex.exp (2 * ↑Real.pi * Complex.I / ↑m) ^ j‖ := by
  have h := factor_eq m k
  have hs := sin_pos' m (by omega)
  have hl := sin_lb m k hk1 hkm
  rw [abs_of_pos hs, abs_of_pos (lt_of_lt_of_le hs hl)] at h
  by_contra hc
  rw [not_le] at hc
  have : ‖∑ j ∈ range k, Complex.exp (2 * ↑Real.pi * Complex.I / ↑m) ^ j‖ *
      (2 * Real.sin (Real.pi / m)) < 1 * (2 * Real.sin (Real.pi / m)) :=
    mul_lt_mul_of_pos_right hc (by linarith)
  linarith

lemma factor_two (m : ℕ) (hm : 4 ≤ m) :
    1 < ‖∑ j ∈ range 2, Complex.exp (2 * ↑Real.pi * Complex.I / ↑m) ^ j‖ := by
  have h := factor_eq m 2
  have hs := sin_pos' m (by omega)
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have e : Real.pi * ((2:ℕ):ℝ) / m = 2 * (Real.pi / m) := by push_cast; ring
  rw [e, Real.sin_two_mul, abs_of_pos hs] at h
  have hc : 1 / 2 < Real.cos (Real.pi / m) := by
    rw [← Real.cos_pi_div_three]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
    apply div_lt_div_of_pos_left hpi (by norm_num) (by linarith)
  have hcpos : 0 < Real.cos (Real.pi / m) := by linarith
  rw [abs_of_pos (by positivity)] at h
  have : ‖∑ j ∈ range 2, Complex.exp (2 * ↑Real.pi * Complex.I / ↑m) ^ j‖ =
      2 * Real.cos (Real.pi / m) := by
    have h2 : 0 < 2 * Real.sin (Real.pi / m) := by linarith
    field_simp at h
    nlinarith
  rw [this]; linarith

lemma norm_gt_one (m n : ℕ) (hm : 4 ≤ m) (hn : 2 ≤ n) (hnm : n < m) :
    1 < ‖∏ i ∈ range n, ∑ j ∈ range (i+1), Complex.exp (2 * ↑Real.pi * Complex.I / ↑m) ^ j‖ := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  rw [prod_range_succ', prod_range_succ', norm_mul, norm_mul]
  have h2 := factor_two m hm
  have hrest : 1 ≤ ‖∏ i ∈ range n', ∑ j ∈ range (i + 1 + 1 + 1),
      Complex.exp (2 * ↑Real.pi * Complex.I / ↑m) ^ j‖ := by
    rw [norm_prod]
    calc (1:ℝ) = ∏ i ∈ range n', (1:ℝ) := by simp
      _ ≤ _ := by
        apply prod_le_prod (fun _ _ => zero_le_one)
        intro i hi
        rw [mem_range] at hi
        exact factor_ge m _ (by omega) (by omega)
  simp only [zero_add, range_one, sum_singleton, pow_zero, norm_one, mul_one]
  have : (∑ j ∈ range (1+1), Complex.exp (2 * ↑Real.pi * Complex.I / ↑m) ^ j) =
      ∑ j ∈ range 2, Complex.exp (2 * ↑Real.pi * Complex.I / ↑m) ^ j := rfl
  rw [this]
  nlinarith


lemma conj_transfer (n m : ℕ) (hm : 0 < m) (z : ℂ) (hz : IsPrimitiveRoot z m)
    (h : ∏ i ∈ range n, ∑ j ∈ range (i+1), z ^ j = -1) :
    ∏ i ∈ range n, ∑ j ∈ range (i+1), Complex.exp (2 * ↑Real.pi * Complex.I / ↑m) ^ j = -1 := by
  have hζ := Complex.isPrimitiveRoot_exp m (by omega)
  have hp : aeval z ((∏ i ∈ range n, ∑ j ∈ range (i+1), (X : ℚ[X]) ^ j) + 1) = 0 := by
    simp [h]
  have hd := minpoly.dvd ℚ z hp
  rw [← cyclotomic_eq_minpoly_rat hz hm, cyclotomic_eq_minpoly_rat hζ hm] at hd
  obtain ⟨q, hq⟩ := hd
  have h0 : aeval (Complex.exp (2 * ↑Real.pi * Complex.I / ↑m))
      ((∏ i ∈ range n, ∑ j ∈ range (i+1), (X : ℚ[X]) ^ j) + 1) = 0 := by
    rw [hq, map_mul, minpoly.aeval, zero_mul]
  simpa [add_eq_zero_iff_eq_neg] using h0

end OMAmo324865H2

theorem OMA.solution : OMA.R_mo_324865_R1.H2 := by
  intro n hn z _ hT hP
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    norm_num at hP
  have hTpos : 0 < ∑ i ∈ range n, i :=
    lt_of_lt_of_le (by norm_num) (single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega : 1 < n)))
  have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hTpos, hT⟩
  have hm : 0 < orderOf z := hfin.orderOf_pos
  have hprim := IsPrimitiveRoot.orderOf z
  have hdvd := orderOf_dvd_of_pow_eq_one hT
  rcases Nat.lt_or_ge (orderOf z) 2 with hm1 | hm2
  · have hz1 : z = 1 := orderOf_eq_one_iff.mp (by omega)
    subst hz1
    have hc : ((∏ i ∈ range n, (i + 1 : ℕ) : ℕ) : ℂ) = -1 := by
      push_cast; simpa using hP
    have := congrArg Complex.re hc
    simp only [Complex.natCast_re, Complex.neg_re, Complex.one_re] at this
    have : (0:ℝ) ≤ ((∏ i ∈ range n, (i + 1 : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  rcases Nat.lt_or_ge n (orderOf z) with hnm | hmn
  · -- large order: transfer to the standard primitive root and bound the norm
    have hn3 : 3 ≤ n := by
      by_contra hc
      obtain rfl : n = 2 := by omega
      have : ∑ i ∈ range 2, i = 1 := by decide
      rw [this] at hdvd
      have := Nat.le_of_dvd one_pos hdvd
      omega
    have hζ := OMAmo324865H2.conj_transfer n (orderOf z) hm z hprim hP
    have hgt := OMAmo324865H2.norm_gt_one (orderOf z) n (by omega) h2 hnm
    rw [hζ, norm_neg, norm_one] at hgt
    exact lt_irrefl _ hgt
  · -- small order: one factor vanishes
    have h0 : ∏ i ∈ range n, ∑ j ∈ range (i+1), z^j = 0 := by
      apply prod_eq_zero (i := orderOf z - 1) (mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel (by omega)]
      exact hprim.geom_sum_eq_zero (by omega)
    rw [h0] at hP
    norm_num at hP
