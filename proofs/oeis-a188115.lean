import OMAStatements.S_oeis_a188115
import Mathlib

namespace ZeroSum

open Finset MeasureTheory Filter
open scoped Topology Real

/-- one factor -/
noncomputable def fac (φ θ : ℝ) (j : ℕ) : ℝ := (Real.cos φ + Real.cos (((j+1 : ℕ) : ℝ) * θ)) / 2
noncomputable def g (n : ℕ) (φ θ : ℝ) : ℝ := ∏ j ∈ range n, fac φ θ j

lemma fac_cont (j : ℕ) : Continuous fun z : ℝ × ℝ => fac z.1 z.2 j := by unfold fac; fun_prop
lemma g_cont (n : ℕ) : Continuous fun z : ℝ × ℝ => g n z.1 z.2 := by
  unfold g; exact continuous_finsetProd _ fun j _ => fac_cont j

lemma fac_abs (φ θ : ℝ) (j : ℕ) : |fac φ θ j| ≤ 1 := by
  unfold fac
  have h1 := Real.neg_one_le_cos φ
  have h2 := Real.cos_le_one φ
  have h3 := Real.neg_one_le_cos (((j+1 : ℕ) : ℝ) * θ)
  have h4 := Real.cos_le_one (((j+1 : ℕ) : ℝ) * θ)
  rw [abs_le]; constructor <;> linarith

/-! ### counting -/

lemma int_exp (m : ℤ) : ∫ θ in (-π)..π, Complex.exp (Complex.I * m * θ) = if m = 0 then 2 * (π : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp; ring
  · have hc : (Complex.I * m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (Complex.I * m * (π : ℝ)) = Complex.exp (Complex.I * m * ((-π : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨m, by push_cast; ring⟩
    rw [this, sub_self, zero_div]

noncomputable def V (n : ℕ) : Finset ℤ := (Icc (-(n : ℤ)) (n : ℤ)).erase 0

lemma V_prod (n : ℕ) (f : ℤ → ℂ) : ∏ k ∈ V n, f k = ∏ j ∈ range n, (f ((j+1 : ℕ) : ℤ) * f (-((j+1 : ℕ) : ℤ))) := by
  induction n with
  | zero => simp [V]
  | succ n ih =>
    have e : V (n+1) = insert (((n+1 : ℕ) : ℤ)) (insert (-((n+1 : ℕ) : ℤ)) (V n)) := by
      ext k
      simp only [V, mem_erase, mem_Icc, mem_insert]
      push_cast
      omega
    rw [e, prod_insert, prod_insert, ih, prod_range_succ]
    · ring
    · simp only [V, mem_erase, mem_Icc]; push_cast; omega
    · simp only [V, mem_erase, mem_Icc, mem_insert]; push_cast; omega

lemma pair (φ θ : ℝ) (j : ℕ) :
    (1 + Complex.exp (Complex.I * (φ + (((j+1 : ℕ) : ℤ) : ℂ) * θ))) *
      (1 + Complex.exp (Complex.I * (φ + ((-((j+1 : ℕ) : ℤ) : ℤ) : ℂ) * θ))) =
    Complex.exp (Complex.I * φ) * (4 * (fac φ θ j : ℂ)) := by
  unfold fac
  push_cast
  rw [Complex.cos, Complex.cos]
  set x := Complex.exp (Complex.I * φ) with hx
  set y := Complex.exp (Complex.I * (((j:ℂ)+1) * θ)) with hy
  have hx0 : x ≠ 0 := Complex.exp_ne_zero _
  have hy0 : y ≠ 0 := Complex.exp_ne_zero _
  have e1 : Complex.exp (Complex.I * (φ + ((j:ℂ)+1) * θ)) = x * y := by rw [hx, hy, ← Complex.exp_add]; congr 1; ring
  have e2 : Complex.exp (Complex.I * (φ + (-((j:ℂ)+1)) * θ)) = x * y⁻¹ := by
    rw [hx, hy, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  have e2' : Complex.exp (Complex.I * (φ + -(1 + (j:ℂ)) * θ)) = x * y⁻¹ := by rw [← e2]; congr 2; ring
  have e3 : Complex.exp ((φ:ℂ) * Complex.I) = x := by rw [hx]; congr 1; ring
  have e4 : Complex.exp (-(φ:ℂ) * Complex.I) = x⁻¹ := by rw [hx, ← Complex.exp_neg]; congr 1; ring
  have e5 : Complex.exp (((j:ℂ)+1) * θ * Complex.I) = y := by rw [hy]; congr 1; ring
  have e6 : Complex.exp (-(((j:ℂ)+1) * θ) * Complex.I) = y⁻¹ := by rw [hy, ← Complex.exp_neg]; congr 1; ring
  rw [e3, e4, e5, e6, e1]
  first | rw [e2] | rw [e2']
  field_simp
  ring

/-- the generating product -/
lemma gen (n : ℕ) (φ θ : ℝ) : ∑ S ∈ (V n).powerset, Complex.exp (Complex.I * (S.card : ℤ) * φ) *
      Complex.exp (Complex.I * ((∑ x ∈ S, x : ℤ) : ℂ) * θ) =
    Complex.exp (Complex.I * (n:ℤ) * φ) * ((4 ^ n * g n φ θ : ℝ) : ℂ) := by
  have h1 : ∏ k ∈ V n, (1 + Complex.exp (Complex.I * (φ + (k:ℂ) * θ))) =
      ∑ S ∈ (V n).powerset, Complex.exp (Complex.I * (S.card : ℤ) * φ) *
      Complex.exp (Complex.I * ((∑ x ∈ S, x : ℤ) : ℂ) * θ) := by
    rw [prod_one_add]
    refine sum_congr rfl fun S _ => ?_
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
    push_cast; ring
  rw [← h1, V_prod]
  have : ∀ j ∈ range n, _ = _ := fun j (_ : j ∈ range n) => pair φ θ j
  rw [prod_congr rfl this, prod_mul_distrib, prod_const, card_range, prod_mul_distrib, prod_const, card_range,
    ← Complex.exp_nat_mul]
  unfold g
  push_cast
  congr 2
  ring

lemma count (n : ℕ) : (OMA.S_oeis_a188115.a n : ℝ) * (4 * π ^ 2) =
    4 ^ n * ∫ φ in (-π)..π, ∫ θ in (-π)..π, g n φ θ := by
  have hpi : (2 * (π:ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  -- inner integral
  have hin : ∀ φ : ℝ, ∫ θ in (-π)..π, (Complex.exp (Complex.I * (n:ℤ) * φ) * ((4 ^ n * g n φ θ : ℝ) : ℂ)) =
      ∑ S ∈ (V n).powerset, Complex.exp (Complex.I * (S.card : ℤ) * φ) *
        (if (∑ x ∈ S, x) = 0 then 2 * (π : ℂ) else 0) := by
    intro φ
    simp only [← gen]
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun S _ => ?_
      rw [intervalIntegral.integral_const_mul, int_exp]
    · intro S _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hout : ∫ φ in (-π)..π, Complex.exp (-(Complex.I * (n:ℤ) * φ)) *
      ∫ θ in (-π)..π, (Complex.exp (Complex.I * (n:ℤ) * φ) * ((4 ^ n * g n φ θ : ℝ) : ℂ)) =
      (OMA.S_oeis_a188115.a n : ℂ) * (4 * π ^ 2) := by
    simp only [hin, mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · have : ∀ S ∈ (V n).powerset, ∫ φ in (-π)..π, Complex.exp (-(Complex.I * (n:ℤ) * φ)) *
          (Complex.exp (Complex.I * (S.card : ℤ) * φ) * (if (∑ x ∈ S, x) = 0 then 2 * (π : ℂ) else 0)) =
          if S.card = n ∧ (∑ x ∈ S, x) = 0 then 4 * (π:ℂ) ^ 2 else 0 := by
        intro S _
        have e : ∀ φ : ℝ, Complex.exp (-(Complex.I * (n:ℤ) * φ)) *
          (Complex.exp (Complex.I * (S.card : ℤ) * φ) * (if (∑ x ∈ S, x) = 0 then 2 * (π : ℂ) else 0)) =
          Complex.exp (Complex.I * (((S.card : ℤ) - (n:ℤ) : ℤ) : ℂ) * φ) * (if (∑ x ∈ S, x) = 0 then 2 * (π : ℂ) else 0) := by
          intro φ
          rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        simp only [e]
        rw [intervalIntegral.integral_mul_const, int_exp]
        by_cases h1 : S.card = n
        · by_cases h2 : (∑ x ∈ S, x) = 0
          · rw [if_pos (by omega), if_pos h2, if_pos ⟨h1, h2⟩]; ring
          · rw [if_neg h2, mul_zero, if_neg (fun h : S.card = n ∧ (∑ x ∈ S, x) = 0 => h2 h.2)]
        · rw [if_neg (by omega), zero_mul, if_neg (fun h : S.card = n ∧ (∑ x ∈ S, x) = 0 => h1 h.1)]
      rw [sum_congr rfl this, ← sum_filter, sum_const, nsmul_eq_mul]
      congr 2
      unfold OMA.S_oeis_a188115.a
      congr 1
      ext S
      simp only [mem_filter, mem_powerset, mem_powersetCard, V]
      tauto
    · intro S _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hre : ∫ φ in (-π)..π, Complex.exp (-(Complex.I * (n:ℤ) * φ)) *
      ∫ θ in (-π)..π, (Complex.exp (Complex.I * (n:ℤ) * φ) * ((4 ^ n * g n φ θ : ℝ) : ℂ)) =
      ((4 ^ n * ∫ φ in (-π)..π, ∫ θ in (-π)..π, g n φ θ : ℝ) : ℂ) := by
    have e : ∀ φ : ℝ, Complex.exp (-(Complex.I * (n:ℤ) * φ)) *
      ∫ θ in (-π)..π, (Complex.exp (Complex.I * (n:ℤ) * φ) * ((4 ^ n * g n φ θ : ℝ) : ℂ)) =
      ((4 ^ n * ∫ θ in (-π)..π, g n φ θ : ℝ) : ℂ) := by
      intro φ
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
    simp only [e]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  rw [hout] at hre
  exact_mod_cast hre

/-! ### far from the origin -/

lemma both (a b : ℝ) (ha : 9/10 < Real.cos a) (hb : 9/10 < Real.cos b) : 6/10 < Real.cos (b - a) := by
  rw [Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.sin_sq_add_cos_sq b
  nlinarith [sq_nonneg (Real.sin a + Real.sin b), mul_pos (sub_pos.2 ha) (sub_pos.2 hb)]

lemma both' (a b : ℝ) (ha : Real.cos a < -(9/10)) (hb : Real.cos b < -(9/10)) : 6/10 < Real.cos (b - a) := by
  rw [Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.sin_sq_add_cos_sq b
  nlinarith [sq_nonneg (Real.sin a + Real.sin b),
    mul_pos (show 0 < -Real.cos a - 9/10 by linarith) (show 0 < -Real.cos b - 9/10 by linarith)]

/-- a shift that rotates by a definite amount -/
lemma shift (n : ℕ) (θ : ℝ) (hn : 0 < n) (h0 : 3 / (2 * n) ≤ θ) (hpi : θ ≤ π) :
    ∃ h : ℕ, 3 * h ≤ 2 * n + 3 ∧ Real.cos (h * θ) ≤ 6/10 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hθ : 0 < θ := lt_of_lt_of_le (by positivity) h0
  have hc1 := Real.cos_one_le
  by_cases h1 : 1 ≤ θ
  · refine ⟨1, by omega, ?_⟩
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hpi h1
    rw [Nat.cast_one, one_mul]; linarith
  · have h1' := not_le.1 h1
    refine ⟨⌈1/θ⌉₊, ?_, ?_⟩
    · have h2 := Nat.ceil_lt_add_one (show 0 ≤ 1/θ by positivity)
      have h3 : 1/θ ≤ 2 * n / 3 := by
        rw [div_le_iff₀ hθ]
        rw [div_le_iff₀ (by positivity)] at h0
        linarith
      have h4 : (3:ℝ) * (⌈1/θ⌉₊ : ℕ) < ((2 * n + 3 : ℕ) : ℝ) := by push_cast; linarith
      have : 3 * ⌈1/θ⌉₊ < 2 * n + 3 := by exact_mod_cast h4
      omega
    · have h2 := Nat.ceil_lt_add_one (show 0 ≤ 1/θ by positivity)
      have h3 := Nat.le_ceil (1/θ)
      have e1 : 1 ≤ (⌈1/θ⌉₊ : ℝ) * θ := by rw [div_le_iff₀ hθ] at h3; exact h3
      have e2 : (⌈1/θ⌉₊ : ℝ) * θ ≤ π := by
        have : (⌈1/θ⌉₊ : ℝ) * θ ≤ (1/θ + 1) * θ := mul_le_mul_of_nonneg_right h2.le hθ.le
        have e : (1/θ + 1) * θ = 1 + θ := by field_simp
        linarith [Real.pi_gt_three]
      have := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) e2 e1
      linarith

/-- at least a sixth of the indices avoid a set with no two elements at distance `h` -/
lemma sparse (n h : ℕ) (B : Finset ℕ) (hB : B ⊆ range n) (hh : 3 * h ≤ 2 * n + 3)
    (hs : ∀ j ∈ B, j + h < n → j + h ∉ B) : n ≤ 6 * (range n \ B).card + 3 := by
  have h1 : (B.filter (fun j => j + h < n)).card ≤ (range n \ B).card := by
    refine card_le_card_of_injOn (fun j => j + h) ?_ ?_
    · intro j hj
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      exact mem_coe.2 (mem_sdiff.2 ⟨mem_range.2 hj2, hs j hj1 hj2⟩)
    · intro a _ b _ hab
      exact Nat.add_right_cancel hab
  have h2 : (range (n - h)).card ≤ (B.filter (fun j => j + h < n)).card + (range n \ B).card := by
    rw [← card_union_of_disjoint]
    · refine card_le_card fun j hj => ?_
      have hj' := mem_range.1 hj
      by_cases hb : j ∈ B
      · exact mem_union_left _ (mem_filter.2 ⟨hb, by omega⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_range.2 (by omega), hb⟩)
    · rw [disjoint_left]
      intro j hj hj'
      exact (mem_sdiff.1 hj').2 (mem_filter.1 hj).1
  rw [card_range] at h2
  omega

lemma prod_bound (n : ℕ) (φ θ : ℝ) (C : Finset ℕ) (hC : C ⊆ range n) (hb : ∀ j ∈ C, |fac φ θ j| ≤ 95/100)
    (hn : n ≤ 6 * C.card + 3) : |g n φ θ| ≤ (995/1000) ^ (n - 3) := by
  unfold g
  rw [abs_prod, ← prod_sdiff hC]
  have h1 : ∏ j ∈ range n \ C, |fac φ θ j| ≤ 1 := prod_le_one (fun _ _ => abs_nonneg _) fun j _ => fac_abs φ θ j
  have h2 : ∏ j ∈ C, |fac φ θ j| ≤ (95/100) ^ C.card := by
    rw [← prod_const]; exact prod_le_prod (fun _ _ => abs_nonneg _) hb
  calc _ ≤ 1 * (95/100 : ℝ) ^ C.card := mul_le_mul h1 h2 (prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
    _ ≤ ((995/1000 : ℝ) ^ 6) ^ C.card := by
        rw [one_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (995/1000 : ℝ) ^ (6 * C.card) := by rw [← pow_mul]
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

lemma g_even (n : ℕ) (φ θ : ℝ) : g n φ θ = g n φ |θ| := by
  unfold g fac
  refine prod_congr rfl fun j _ => ?_
  have : ((j+1 : ℕ) : ℝ) * |θ| = |((j+1 : ℕ) : ℝ) * θ| := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ ((j+1 : ℕ) : ℝ) by positivity)]
  rw [this, Real.cos_abs]

lemma far1 (n : ℕ) (φ θ : ℝ) (hn : 0 < n) (h0 : 3 / (2 * n) ≤ θ) (hpi : θ ≤ π) :
    |g n φ θ| ≤ (995/1000) ^ (n - 3) := by
  obtain ⟨h, hh, hcos⟩ := shift n θ hn h0 hpi
  rcases le_total 0 (Real.cos φ) with hφ | hφ
  · set B := (range n).filter (fun j => 9/10 < Real.cos (((j+1 : ℕ) : ℝ) * θ)) with hB
    refine prod_bound n φ θ (range n \ B) sdiff_subset ?_ (sparse n h B (filter_subset _ _) hh ?_)
    · intro j hj
      obtain ⟨hj1, hj2⟩ := mem_sdiff.1 hj
      have : Real.cos (((j+1 : ℕ) : ℝ) * θ) ≤ 9/10 := by
        by_contra hc
        exact hj2 (mem_filter.2 ⟨hj1, not_le.1 hc⟩)
      have h1 := Real.cos_le_one φ
      have h3 := Real.neg_one_le_cos (((j+1 : ℕ) : ℝ) * θ)
      unfold fac
      rw [abs_le]; constructor <;> linarith
    · intro j hj hjn hj'
      have a1 := (mem_filter.1 hj).2
      have a2 := (mem_filter.1 hj').2
      have := both _ _ a1 a2
      rw [show ((j + h + 1 : ℕ) : ℝ) * θ - ((j+1 : ℕ) : ℝ) * θ = h * θ by push_cast; ring] at this
      linarith
  · set B := (range n).filter (fun j => Real.cos (((j+1 : ℕ) : ℝ) * θ) < -(9/10)) with hB
    refine prod_bound n φ θ (range n \ B) sdiff_subset ?_ (sparse n h B (filter_subset _ _) hh ?_)
    · intro j hj
      obtain ⟨hj1, hj2⟩ := mem_sdiff.1 hj
      have : -(9/10) ≤ Real.cos (((j+1 : ℕ) : ℝ) * θ) := by
        by_contra hc
        exact hj2 (mem_filter.2 ⟨hj1, not_le.1 hc⟩)
      have h1 := Real.neg_one_le_cos φ
      have h3 := Real.cos_le_one (((j+1 : ℕ) : ℝ) * θ)
      unfold fac
      rw [abs_le]; constructor <;> linarith
    · intro j hj hjn hj'
      have a1 := (mem_filter.1 hj).2
      have a2 := (mem_filter.1 hj').2
      have := both' _ _ a1 a2
      rw [show ((j + h + 1 : ℕ) : ℝ) * θ - ((j+1 : ℕ) : ℝ) * θ = h * θ by push_cast; ring] at this
      linarith

lemma small_arg (n j : ℕ) (θ : ℝ) (hn : 0 < n) (hj : j < n) (hθ : |θ| ≤ 3 / (2 * n)) :
    |((j+1 : ℕ) : ℝ) * θ| ≤ 3/2 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hj' : ((j+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
  rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ ((j+1 : ℕ) : ℝ) by positivity)]
  calc ((j+1 : ℕ) : ℝ) * |θ| ≤ n * (3 / (2 * n)) := mul_le_mul hj' hθ (abs_nonneg _) hn0.le
    _ = 3/2 := by field_simp

lemma far2 (n : ℕ) (φ θ : ℝ) (hn : 0 < n) (hθ : |θ| ≤ 3 / (2 * n)) (h1 : 1 ≤ |φ|) (hpi : |φ| ≤ π) :
    |g n φ θ| ≤ (995/1000) ^ (n - 3) := by
  refine prod_bound n φ θ (range n) subset_rfl ?_ (by rw [card_range]; omega)
  intro j hj
  have hs := small_arg n j θ hn (mem_range.1 hj) hθ
  have hc : 0 ≤ Real.cos (((j+1 : ℕ) : ℝ) * θ) := by
    have := abs_le.1 hs
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  have hφ : Real.cos φ ≤ 5/9 := by
    rw [← Real.cos_abs]
    exact (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hpi h1).trans Real.cos_one_le
  have h2 := Real.neg_one_le_cos φ
  have h3 := Real.cos_le_one (((j+1 : ℕ) : ℝ) * θ)
  unfold fac
  rw [abs_le]; constructor <;> linarith

lemma far (n : ℕ) (φ θ : ℝ) (hn : 0 < n) (hφ : |φ| ≤ π) (hθ : |θ| ≤ π) (h : 1 ≤ |φ| ∨ 3 / (2 * n) ≤ |θ|) :
    |g n φ θ| ≤ (995/1000) ^ (n - 3) := by
  by_cases hc : 3 / (2 * (n:ℝ)) ≤ |θ|
  · rw [g_even]; exact far1 n φ |θ| hn hc hθ
  · exact far2 n φ θ hn (not_le.1 hc).le (h.resolve_right hc) hφ

/-! ### near the origin -/

lemma sum_sq (n : ℕ) : ∑ j ∈ range n, (((j+1 : ℕ) : ℝ)) ^ 2 = n * (n+1) * (2*n+1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma cq (x : ℝ) (hx : |x| ≤ π) : Real.cos x ≤ 1 - 2 / π ^ 2 * x ^ 2 := by
  have hp := Real.pi_pos
  have h1 : Real.cos x = 1 - 2 * Real.sin (|x| / 2) ^ 2 := by
    rw [← Real.cos_abs x]
    have := Real.cos_two_mul (|x| / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at this
    have h2 := Real.sin_sq_add_cos_sq (|x| / 2)
    linarith
  have h2 := Real.mul_le_sin (x := |x| / 2) (by positivity) (by linarith)
  have h3 : (2 / π * (|x| / 2)) ^ 2 ≤ Real.sin (|x| / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h4 : (2 / π * (|x| / 2)) ^ 2 = x ^ 2 / π ^ 2 := by rw [← sq_abs x]; field_simp
  rw [h1]
  have h5 : 2 / π ^ 2 * x ^ 2 = 2 * (x ^ 2 / π ^ 2) := by ring
  rw [h5]; linarith

lemma near (n : ℕ) (φ θ : ℝ) (hn : 0 < n) (hφ : |φ| ≤ 1) (hθ : |θ| ≤ 3 / (2 * n)) :
    |g n φ θ| ≤ Real.exp (-((n * φ ^ 2 + n ^ 3 / 3 * θ ^ 2) / π ^ 2)) := by
  have hp := Real.pi_pos
  have hb : ∀ j ∈ range n, |fac φ θ j| ≤ Real.exp (-((φ ^ 2 + (((j+1 : ℕ) : ℝ) * θ) ^ 2) / π ^ 2)) := by
    intro j hj
    have hs := small_arg n j θ hn (mem_range.1 hj) hθ
    have h3 := Real.pi_gt_three
    have c1 := cq φ (by linarith)
    have c2 := cq (((j+1 : ℕ) : ℝ) * θ) (by linarith)
    have p1 : 0 ≤ Real.cos φ := by
      have := abs_le.1 hφ
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have p2 : 0 ≤ Real.cos (((j+1 : ℕ) : ℝ) * θ) := by
      have := abs_le.1 hs
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    unfold fac
    rw [abs_of_nonneg (by linarith)]
    have e := Real.add_one_le_exp (-((φ ^ 2 + (((j+1 : ℕ) : ℝ) * θ) ^ 2) / π ^ 2))
    have : (φ ^ 2 + (((j+1 : ℕ) : ℝ) * θ) ^ 2) / π ^ 2 =
        (2 / π ^ 2 * φ ^ 2 + 2 / π ^ 2 * (((j+1 : ℕ) : ℝ) * θ) ^ 2) / 2 := by field_simp
    linarith
  unfold g
  rw [abs_prod]
  refine (prod_le_prod (fun _ _ => abs_nonneg _) hb).trans ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.2
  rw [sum_neg_distrib, ← sum_div, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  simp only [mul_pow]
  rw [← sum_mul, sum_sq]
  have hn0 : (0:ℝ) ≤ n := by positivity
  have : (n:ℝ) ^ 3 / 3 * θ ^ 2 ≤ n * (n+1) * (2*n+1) / 6 * θ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (n:ℝ)]) (sq_nonneg _)
  rw [neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma prod_diff (N : ℕ) (a b : ℕ → ℝ) (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) :
    |∏ i ∈ range N, a i - ∏ i ∈ range N, b i| ≤ ∑ i ∈ range N, |a i - b i| := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have hpb : |∏ i ∈ range N, b i| ≤ 1 := by
      rw [abs_prod]; exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hb i)
    calc _ = |(∏ i ∈ range N, a i - ∏ i ∈ range N, b i) * a N + (∏ i ∈ range N, b i) * (a N - b N)| := by
          congr 1; ring
      _ ≤ |∏ i ∈ range N, a i - ∏ i ∈ range N, b i| * |a N| + |∏ i ∈ range N, b i| * |a N - b N| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_); rw [abs_mul, abs_mul]
      _ ≤ _ := add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (ha N)).trans ih)
          (mul_le_of_le_one_left (abs_nonneg _) hpb)

noncomputable def s1 (n : ℕ) : ℝ := Real.sqrt n
noncomputable def s2 (n : ℕ) : ℝ := n * Real.sqrt n

lemma clt (u v : ℝ) : Tendsto (fun n : ℕ => g n (u / s1 n) (v / s2 n)) atTop (𝓝 (Real.exp (-(u ^ 2 / 4 + v ^ 2 / 12)))) := by
  set M : ℝ := u ^ 2 + v ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have hi : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  -- the Gaussian product
  have hgauss : Tendsto (fun n : ℕ => Real.exp (-(u ^ 2 / 4 + v ^ 2 / 12 * ((1 + 1 / (n:ℝ)) * (1 + 1/2 * (1 / (n:ℝ))))))) atTop
      (𝓝 (Real.exp (-(u ^ 2 / 4 + v ^ 2 / 12)))) := by
    have := (((hi.const_add 1).mul ((hi.const_mul (1/2)).const_add 1)).const_mul (v ^ 2 / 12)).const_add (u ^ 2 / 4)
    norm_num at this
    refine (Real.continuous_exp.tendsto _).comp (Tendsto.neg ?_)
    norm_num
    exact this
  have herr : Tendsto (fun n : ℕ => M ^ 2 * (1 / (n:ℝ))) atTop (𝓝 0) := by
    have := hi.const_mul (M ^ 2); rwa [mul_zero] at this
  have hd : ∀ᶠ n : ℕ in atTop, |g n (u / s1 n) (v / s2 n) -
      Real.exp (-(u ^ 2 / 4 + v ^ 2 / 12 * ((1 + 1 / (n:ℝ)) * (1 + 1/2 * (1 / (n:ℝ))))))| ≤ M ^ 2 * (1 / (n:ℝ)) := by
    have hsm := (hi.const_mul M)
    rw [mul_zero] at hsm
    filter_upwards [hsm.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)), eventually_gt_atTop 0] with n h1 hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    set φ := u / s1 n with hφ
    set θ := v / s2 n with hθ
    have e1 : φ ^ 2 = u ^ 2 / n := by rw [hφ, div_pow]; unfold s1; rw [Real.sq_sqrt hn0.le]
    have e2 : θ ^ 2 = v ^ 2 / n ^ 3 := by
      rw [hθ, div_pow]; unfold s2; rw [mul_pow, Real.sq_sqrt hn0.le]; congr 1
    have eb : Real.exp (-(u ^ 2 / 4 + v ^ 2 / 12 * ((1 + 1 / (n:ℝ)) * (1 + 1/2 * (1 / (n:ℝ)))))) =
        ∏ j ∈ range n, Real.exp (-((φ ^ 2 + (((j+1 : ℕ) : ℝ) * θ) ^ 2) / 4)) := by
      rw [← Real.exp_sum, sum_neg_distrib, ← sum_div, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      simp only [mul_pow]
      rw [← sum_mul, sum_sq, e1, e2]
      congr 2
      field_simp
      ring
    rw [eb]
    unfold g
    refine (prod_diff n (fac φ θ) _ (fac_abs φ θ) (fun j => ?_)).trans ?_
    · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have : 0 ≤ (φ ^ 2 + (((j+1 : ℕ) : ℝ) * θ) ^ 2) / 4 := by positivity
      linarith
    · have hterm : ∀ j ∈ range n, |fac φ θ j - Real.exp (-((φ ^ 2 + (((j+1 : ℕ) : ℝ) * θ) ^ 2) / 4))| ≤ (M / n) ^ 2 := by
        intro j hj
        have hj' : ((j+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast mem_range.1 hj
        set y := ((j+1 : ℕ) : ℝ) * θ with hy
        have hy2 : y ^ 2 ≤ v ^ 2 / n := by
          rw [hy, mul_pow, e2]
          calc (((j+1 : ℕ) : ℝ)) ^ 2 * (v ^ 2 / n ^ 3) ≤ (n:ℝ) ^ 2 * (v ^ 2 / n ^ 3) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj' 2) (by positivity)
            _ = v ^ 2 / n := by field_simp
        have hMn : M / n ≤ 1 := by rw [mul_one_div] at h1; exact h1.le
        have hsum : φ ^ 2 + y ^ 2 ≤ M / n := by rw [hM, add_div]; linarith
        have p1 : 0 ≤ φ ^ 2 := sq_nonneg _
        have p2 : 0 ≤ y ^ 2 := sq_nonneg _
        have b1 : |φ| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith
        have b2 : |y| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith
        have c1' : |Real.cos φ - (1 - φ ^ 2 / 2)| ≤ (φ ^ 2) ^ 2 * (5 / 96) := by
          refine (Real.cos_bound b1).trans (le_of_eq ?_)
          rw [← pow_mul, ← abs_pow, abs_of_nonneg (by positivity)]
        have c2' : |Real.cos y - (1 - y ^ 2 / 2)| ≤ (y ^ 2) ^ 2 * (5 / 96) := by
          refine (Real.cos_bound b2).trans (le_of_eq ?_)
          rw [← pow_mul, ← abs_pow, abs_of_nonneg (by positivity)]
        set z := (φ ^ 2 + y ^ 2) / 4 with hz
        have hz0 : 0 ≤ z := by positivity
        have hz1 : z ≤ 1 := by rw [hz]; linarith
        have hexp : |Real.exp (-z) - (1 - z)| ≤ z ^ 2 := by
          have := Real.abs_exp_sub_one_sub_id_le (x := -z) (by rw [abs_neg, abs_of_nonneg hz0]; exact hz1)
          rw [show Real.exp (-z) - 1 - -z = Real.exp (-z) - (1 - z) by ring] at this
          simpa using this
        have h1' := abs_le.1 c1'
        have h2' := abs_le.1 c2'
        have h3' := abs_le.1 hexp
        have hS : (φ ^ 2 + y ^ 2) ^ 2 ≤ (M / n) ^ 2 := pow_le_pow_left₀ (by positivity) hsum 2
        have hq : (φ ^ 2) ^ 2 + (y ^ 2) ^ 2 ≤ (φ ^ 2 + y ^ 2) ^ 2 := by nlinarith [mul_nonneg p1 p2]
        have hzz : z ^ 2 = (φ ^ 2 + y ^ 2) ^ 2 / 16 := by rw [hz]; ring
        unfold fac
        rw [← hy, abs_le]
        constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2, h3'.1, h3'.2]
      refine (sum_le_sum hterm).trans (le_of_eq ?_)
      rw [sum_const, card_range, nsmul_eq_mul]
      field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hg0 := (tendsto_iff_norm_sub_tendsto_zero.1 hgauss)
  have htot := herr.add hg0
  rw [add_zero] at htot
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ htot
  filter_upwards [hd] with n h
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Real.exp (-(u ^ 2 / 4 + v ^ 2 / 12 *
    ((1 + 1 / (n:ℝ)) * (1 + 1/2 * (1 / (n:ℝ))))))) _).trans (add_le_add ?_ le_rfl)
  rw [Real.norm_eq_abs]; exact h


/-! ### assembling -/

lemma gs_cont (n : ℕ) (a b : ℝ) : Continuous fun z : ℝ × ℝ => g n (z.1 / a) (z.2 / b) := by
  unfold g
  refine continuous_finsetProd _ fun j _ => ?_
  unfold fac
  fun_prop

noncomputable def box : Set (ℝ × ℝ) := Set.Ioc (-π) π ×ˢ Set.Ioc (-π) π
noncomputable def D (n : ℕ) : Set (ℝ × ℝ) := Set.Ioc (-1) 1 ×ˢ Set.Ioc (-(3 / (2 * (n:ℝ)))) (3 / (2 * (n:ℝ)))

noncomputable def GG (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  Set.indicator (Set.Ioc (-s1 n) (s1 n) ×ˢ Set.Ioc (-(3/2 * s1 n)) (3/2 * s1 n))
    (fun z : ℝ × ℝ => g n (z.1 / s1 n) (z.2 / s2 n)) z

lemma GG_lim (z : ℝ × ℝ) : Tendsto (fun n => GG n z) atTop (𝓝 (Real.exp (-(z.1 ^ 2 / 4 + z.2 ^ 2 / 12)))) := by
  have hs : Tendsto s1 atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine (clt z.1 z.2).congr' ?_
  filter_upwards [hs.eventually_gt_atTop |z.1|, hs.eventually_gt_atTop |z.2|] with n h1 h2
  unfold GG
  rw [Set.indicator_of_mem]
  have a1 := abs_lt.1 h1
  have a2 := abs_lt.1 h2
  have : 0 ≤ s1 n := Real.sqrt_nonneg _
  exact ⟨⟨a1.1, a1.2.le⟩, ⟨by linarith, by linarith⟩⟩

lemma GG_bound (n : ℕ) (hn : 0 < n) (z : ℝ × ℝ) :
    ‖GG n z‖ ≤ Real.exp (-(1 / π ^ 2) * z.1 ^ 2) * Real.exp (-(1 / (3 * π ^ 2)) * z.2 ^ 2) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < s1 n := Real.sqrt_pos.2 hn0
  have hs2 : 0 < s2 n := mul_pos hn0 hs0
  unfold GG
  by_cases hz : z ∈ Set.Ioc (-s1 n) (s1 n) ×ˢ Set.Ioc (-(3/2 * s1 n)) (3/2 * s1 n)
  · rw [Set.indicator_of_mem hz, Real.norm_eq_abs]
    obtain ⟨h1, h2⟩ := hz
    have e1 : |z.1 / s1 n| ≤ 1 := by
      rw [abs_div, abs_of_pos hs0, div_le_one hs0]; exact abs_le.2 ⟨h1.1.le, h1.2⟩
    have e2 : |z.2 / s2 n| ≤ 3 / (2 * n) := by
      rw [abs_div, abs_of_pos hs2, div_le_div_iff₀ hs2 (by positivity)]
      have : |z.2| ≤ 3/2 * s1 n := abs_le.2 ⟨h2.1.le, h2.2⟩
      unfold s2; unfold s1 at this
      nlinarith
    refine (near n _ _ hn e1 e2).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    rw [div_pow, div_pow]
    unfold s1 s2
    rw [mul_pow, Real.sq_sqrt hn0.le]
    have := Real.pi_pos
    field_simp
    ring
  · rw [Set.indicator_of_notMem hz, norm_zero]; positivity

lemma GG_int : Tendsto (fun n => ∫ z, GG n z) atTop (𝓝 (4 * Real.sqrt 3 * π)) := by
  have hp := Real.pi_pos
  have hbi : Integrable (fun z : ℝ × ℝ => Real.exp (-(1 / π ^ 2) * z.1 ^ 2) * Real.exp (-(1 / (3 * π ^ 2)) * z.2 ^ 2)) := by
    exact (integrable_exp_neg_mul_sq (by positivity)).mul_prod (integrable_exp_neg_mul_sq (by positivity))
  have hlim : ∫ z : ℝ × ℝ, Real.exp (-(z.1 ^ 2 / 4 + z.2 ^ 2 / 12)) = 4 * Real.sqrt 3 * π := by
    have e : ∀ z : ℝ × ℝ, Real.exp (-(z.1 ^ 2 / 4 + z.2 ^ 2 / 12)) =
        Real.exp (-(1/4) * z.1 ^ 2) * Real.exp (-(1/12) * z.2 ^ 2) := by
      intro z; rw [← Real.exp_add]; congr 1; ring
    simp only [e]
    rw [Measure.volume_eq_prod, integral_prod_mul (fun x => Real.exp (-(1/4) * x ^ 2)) (fun y => Real.exp (-(1/12) * y ^ 2)),
      integral_gaussian, integral_gaussian, ← Real.sqrt_mul (by positivity),
      show π / (1/4) * (π / (1/12)) = (4 * π) ^ 2 * 3 by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbi (Eventually.of_forall GG_lim)
  · refine Eventually.of_forall fun n => ?_
    unfold GG
    refine AEStronglyMeasurable.indicator ?_ (measurableSet_Ioc.prod measurableSet_Ioc)
    exact (gs_cont n (s1 n) (s2 n)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact Eventually.of_forall (GG_bound n hn)

lemma g_int (n : ℕ) (a b c d : ℝ) : IntegrableOn (fun z : ℝ × ℝ => g n z.1 z.2) (Set.Ioc a b ×ˢ Set.Ioc c d) := by
  have hK : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) := isCompact_Icc.prod isCompact_Icc
  exact ((g_cont n).continuousOn.integrableOn_compact hK).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

lemma scale (n : ℕ) (hn : 0 < n) : ∫ z, GG n z = (n:ℝ) ^ 2 * ∫ z in D n, g n z.1 z.2 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < s1 n := Real.sqrt_pos.2 hn0
  have hs2 : 0 < s2 n := mul_pos hn0 hs0
  have hsq : s1 n * s1 n = n := Real.mul_self_sqrt hn0.le
  have hcont := gs_cont n (s1 n) (s2 n)
  unfold GG D
  rw [integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc), Measure.volume_eq_prod, setIntegral_prod, setIntegral_prod]
  · rw [← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le (by norm_num)]
    have e1 : ∀ u : ℝ, ∫ v in Set.Ioc (-(3/2 * s1 n)) (3/2 * s1 n), g n (u / s1 n) (v / s2 n) =
        s2 n * ∫ θ in Set.Ioc (-(3 / (2 * (n:ℝ)))) (3 / (2 * (n:ℝ))), g n (u / s1 n) θ := by
      intro u
      rw [← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le (by
        have : 0 ≤ 3 / (2 * (n:ℝ)) := by positivity
        linarith)]
      have := intervalIntegral.integral_comp_div (a := -(3/2 * s1 n)) (b := 3/2 * s1 n) (g n (u / s1 n)) hs2.ne'
      have b1 : 3/2 * s1 n / s2 n = 3 / (2 * (n:ℝ)) := by unfold s2; unfold s1 at *; field_simp
      rw [neg_div, b1, smul_eq_mul] at this
      exact this
    simp only [e1]
    rw [intervalIntegral.integral_const_mul]
    have := intervalIntegral.integral_comp_div (a := -s1 n) (b := s1 n)
      (fun φ => ∫ θ in Set.Ioc (-(3 / (2 * (n:ℝ)))) (3 / (2 * (n:ℝ))), g n φ θ) hs0.ne'
    rw [neg_div, div_self hs0.ne', smul_eq_mul] at this
    rw [this, ← mul_assoc]
    congr 1
    unfold s2
    unfold s1 at hsq ⊢
    rw [mul_assoc, hsq]; ring
  · rw [← Measure.volume_eq_prod]; exact g_int n _ _ _ _
  · rw [← Measure.volume_eq_prod]
    have hK : IsCompact (Set.Icc (-s1 n) (s1 n) ×ˢ Set.Icc (-(3/2 * s1 n)) (3/2 * s1 n)) := isCompact_Icc.prod isCompact_Icc
    exact (hcont.continuousOn.integrableOn_compact hK).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

lemma D_sub (n : ℕ) (hn : 0 < n) : D n ⊆ box := by
  have hp := Real.pi_gt_three
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have : 3 / (2 * (n:ℝ)) ≤ 3 := by rw [div_le_iff₀ (by positivity)]; linarith
  exact Set.prod_mono (Set.Ioc_subset_Ioc (by linarith) (by linarith)) (Set.Ioc_subset_Ioc (by linarith) (by linarith))

lemma rest (n : ℕ) (hn : 0 < n) : |∫ z in box \ D n, g n z.1 z.2| ≤ (995/1000) ^ (n-3) * (4 * π ^ 2) := by
  have hp := Real.pi_pos
  have hvol : volume (box \ D n) ≤ ENNReal.ofReal (4 * π ^ 2) := by
    refine (measure_mono Set.diff_subset).trans (le_of_eq ?_)
    unfold box
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have hfin : volume (box \ D n) < ⊤ := hvol.trans_lt ENNReal.ofReal_lt_top
  have := norm_setIntegral_le_of_norm_le_const (f := fun z : ℝ × ℝ => g n z.1 z.2) (C := (995/1000) ^ (n-3)) hfin (by
    rintro ⟨φ, θ⟩ ⟨⟨h1, h2⟩, h3⟩
    rw [Real.norm_eq_abs]
    refine far n φ θ hn (abs_le.2 ⟨h1.1.le, h1.2⟩) (abs_le.2 ⟨h2.1.le, h2.2⟩) ?_
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    have a1 := abs_lt.1 hc.1
    have a2 := abs_lt.1 hc.2
    exact h3 ⟨⟨a1.1, a1.2.le⟩, ⟨a2.1, a2.2.le⟩⟩)
  rw [Real.norm_eq_abs] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hvol

lemma total : Tendsto (fun n : ℕ => (n:ℝ) ^ 2 * ∫ φ in (-π)..π, ∫ θ in (-π)..π, g n φ θ) atTop (𝓝 (4 * Real.sqrt 3 * π)) := by
  have hp := Real.pi_pos
  have hsmall : Tendsto (fun n : ℕ => (n:ℝ) ^ 2 * ((995/1000) ^ (n-3) * (4 * π ^ 2))) atTop (𝓝 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := (995/1000 : ℝ)) (by
      rw [abs_of_pos (by norm_num)]; norm_num)).mul_const (4 * π ^ 2 / (995/1000) ^ 3)
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have : (995/1000 : ℝ) ^ n = (995/1000) ^ (n-3) * (995/1000) ^ 3 := by rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  have hdiff : Tendsto (fun n : ℕ => (n:ℝ) ^ 2 * ∫ z in box \ D n, g n z.1 z.2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsmall
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left (rest n hn) (by positivity)
  have := GG_int.add hdiff
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [scale n hn, ← mul_add]
  congr 1
  have h1 : ∫ φ in (-π)..π, ∫ θ in (-π)..π, g n φ θ = ∫ z in box, g n z.1 z.2 := by
    unfold box
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact g_int n _ _ _ _),
      intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioc fun φ _ => ?_
    simp only
    rw [intervalIntegral.integral_of_le (by linarith)]
  rw [h1]
  have hD : MeasurableSet (D n) := measurableSet_Ioc.prod measurableSet_Ioc
  have := integral_inter_add_diff (μ := volume) (s := box) hD (g_int n (-π) π (-π) π)
  rw [Set.inter_eq_self_of_subset_right (D_sub n hn)] at this
  exact this

end ZeroSum

open ZeroSum Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a188115.main := by
  have hp := Real.pi_pos
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h := total.div_const (4 * Real.sqrt 3 * Real.pi)
    have hs : 0 < Real.sqrt 3 := by positivity
    rw [div_self (by positivity)] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hc := count n
    have ha : (OMA.S_oeis_a188115.a n : ℝ) = 4 ^ n * (∫ φ in (-Real.pi)..Real.pi, ∫ θ in (-Real.pi)..Real.pi, g n φ θ) / (4 * Real.pi ^ 2) := by
      rw [← hc]; field_simp
    simp only [Pi.div_apply]
    rw [ha]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    positivity
