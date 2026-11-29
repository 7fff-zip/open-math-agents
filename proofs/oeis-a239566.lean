import OMAStatements.S_oeis_a239566
import Mathlib

namespace OMA.A239566Proof

open OMA.S_oeis_a239566

private lemma sum_geom_two (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 : ℝ) ^ i = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_inv_pow_eq_div {x : ℝ} (hx : x ≠ 0) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i / x ^ n = ∑ i ∈ Finset.range n, (x⁻¹) ^ (i + 1) := by
  rw [← Finset.sum_range_reflect (fun i => x ^ i / x ^ n) n]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i < n := Finset.mem_range.mp hi
  have hsub : n - 1 - i + (i + 1) = n := by omega
  conv_lhs => rhs; rw [← hsub]
  rw [pow_add, div_mul_cancel_left₀ (pow_ne_zero _ hx), inv_pow]

private lemma exists_nbonacci_root {n : ℕ} (hn : 2 ≤ n) :
    ∃ c ∈ Set.Ioo (1 : ℝ) 2, c ^ n = ∑ i ∈ Finset.range n, c ^ i := by
  let g : ℝ → ℝ := fun x => x ^ n - ∑ i ∈ Finset.range n, x ^ i
  have hcont : Continuous g :=
    (continuous_pow n).sub (continuous_finsetSum _ fun i _ => continuous_pow i)
  have hg1 : g 1 < 0 := by
    simp only [g, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hg2 : 0 < g 2 := by
    simp only [g, sum_geom_two]
    norm_num
  have hmem : (0 : ℝ) ∈ Set.Ioo (g 1) (g 2) := ⟨hg1, hg2⟩
  obtain ⟨c, hcIoo, hgc⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont.continuousOn hmem
  exact ⟨c, hcIoo, sub_eq_zero.mp hgc⟩

private lemma sum_inv_pow_strictAnti {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (fun x : ℝ => ∑ i ∈ Finset.range n, (x⁻¹) ^ (i + 1)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hinv : y⁻¹ < x⁻¹ := inv_lt_inv₀ hy0 hx0 |>.mpr hxy
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨0, Finset.mem_range.mpr hn, ?_⟩
  · exact pow_le_pow_left₀ (by positivity) (le_of_lt hinv) (i + 1)
  · simpa using hinv

private lemma nbonacci_spec {n : ℕ} (hn : 2 ≤ n) :
    1 < nbonacci n ∧ nbonacci n < 2 ∧
      (nbonacci n) ^ n = ∑ i ∈ Finset.range n, (nbonacci n) ^ i ∧
      ∑ i ∈ Finset.range n, ((nbonacci n)⁻¹) ^ (i + 1) = 1 := by
  obtain ⟨c, hcIoo, hceq⟩ := exists_nbonacci_root hn
  have hc_pos : 0 < c := lt_trans zero_lt_one hcIoo.1
  have hS_eq : {x : ℝ | 0 < x ∧ x ^ n = ∑ i ∈ Finset.range n, x ^ i} = {c} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx0, hxeq⟩
      have hsum_x : ∑ i ∈ Finset.range n, (x⁻¹) ^ (i + 1) = 1 := by
        rw [← sum_inv_pow_eq_div (ne_of_gt hx0) n, ← Finset.sum_div, ← hxeq,
          div_self (pow_ne_zero _ (ne_of_gt hx0))]
      have hsum_c : ∑ i ∈ Finset.range n, (c⁻¹) ^ (i + 1) = 1 := by
        rw [← sum_inv_pow_eq_div (ne_of_gt hc_pos) n, ← Finset.sum_div, ← hceq,
          div_self (pow_ne_zero _ (ne_of_gt hc_pos))]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := sum_inv_pow_strictAnti (by omega : 1 ≤ n) hx0 hc_pos hlt
        linarith
      · have := sum_inv_pow_strictAnti (by omega : 1 ≤ n) hc_pos hx0 hgt
        linarith
    · rintro rfl
      exact ⟨hc_pos, hceq⟩
  have hnb : nbonacci n = c := by
    rw [nbonacci, hS_eq, csSup_singleton]
  rw [hnb]
  refine ⟨hcIoo.1, hcIoo.2, hceq, ?_⟩
  rw [← sum_inv_pow_eq_div (ne_of_gt hc_pos) n, ← Finset.sum_div, ← hceq,
    div_self (pow_ne_zero _ (ne_of_gt hc_pos))]

private lemma complex_two_mul_sub_one_sq (w : ℂ) :
    ‖2 * w - 1‖ ^ 2 = 4 * ‖w‖ ^ 2 - 4 * w.re + 1 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

private lemma real_eq_of_norm_two_mul_sub_one {w : ℂ} (h : ‖2 * w - 1‖ = 2 * ‖w‖ - 1) :
    w = (‖w‖ : ℂ) := by
  have hsq : ‖2 * w - 1‖ ^ 2 = (2 * ‖w‖ - 1) ^ 2 := by rw [h]
  rw [complex_two_mul_sub_one_sq] at hsq
  have hre : w.re = ‖w‖ := by linarith
  have hns : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have him : w.im = 0 := by
    have him2 : w.im ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp him2
  apply Complex.ext
  · simp [hre]
  · simp [him]

private lemma factor_two_sub_one_sub_pow (t : ℝ) (n : ℕ) :
    2 * t - 1 - t ^ (n + 1) = (1 - t) * (∑ i ∈ Finset.range n, t ^ (i + 1) - 1) := by
  induction n with
  | zero =>
    simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    calc
      2 * t - 1 - t ^ (n + 1) * t
          = (2 * t - 1 - t ^ (n + 1)) + (1 - t) * t ^ (n + 1) := by ring
      _ = (1 - t) * (∑ i ∈ Finset.range n, t ^ (i + 1) - 1) + (1 - t) * t ^ (n + 1) := by rw [ih]
      _ = (1 - t) * (∑ i ∈ Finset.range n, t ^ (i + 1) + t ^ (n + 1) - 1) := by ring

end OMA.A239566Proof

open OMA.A239566Proof OMA.S_oeis_a239566

theorem OMA.solution : type_of% @OMA.S_oeis_a239566.main := by
  intro n hn z hz hzne
  obtain ⟨hc1, _, hceq, hcsum⟩ := nbonacci_spec hn
  set c := nbonacci n
  have hc_pos : 0 < c := lt_trans zero_lt_one hc1
  by_contra hge
  push Not at hge
  have hz_norm_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hge
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_norm_pos
  have hz_eq : z ^ n = ∑ i ∈ Finset.range n, z ^ i := sub_eq_zero.mp hz
  have hz_le_c : ‖z‖ ≤ c := by
    by_contra hgt
    push Not at hgt
    have htri : ‖z‖ ^ n ≤ ∑ i ∈ Finset.range n, ‖z‖ ^ i := by
      calc
        ‖z‖ ^ n = ‖z ^ n‖ := (norm_pow z n).symm
        _ = ‖∑ i ∈ Finset.range n, z ^ i‖ := by rw [hz_eq]
        _ ≤ ∑ i ∈ Finset.range n, ‖z ^ i‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range n, ‖z‖ ^ i := Finset.sum_congr rfl fun i _ => norm_pow z i
    have hdiv : 1 ≤ ∑ i ∈ Finset.range n, (‖z‖⁻¹) ^ (i + 1) := by
      rw [← sum_inv_pow_eq_div (ne_of_gt hz_norm_pos) n, ← Finset.sum_div,
        one_le_div (pow_pos hz_norm_pos n)]
      exact htri
    have hinv_lt : c < ‖z‖ → ‖z‖⁻¹ < c⁻¹ := fun h => inv_lt_inv₀ hz_norm_pos hc_pos |>.mpr h
    have hlt_sum : ∑ i ∈ Finset.range n, (‖z‖⁻¹) ^ (i + 1) <
        ∑ i ∈ Finset.range n, (c⁻¹) ^ (i + 1) := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      · exact pow_le_pow_left₀ (by positivity) (le_of_lt (hinv_lt hgt)) (i + 1)
      · simpa using hinv_lt hgt
    linarith
  have hz_ne_one : z ≠ 1 := by
    rintro rfl
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hz
    have hcast : ((1 - (n : ℂ)) = 0) := by simpa using hz
    have : (1 : ℂ) = (n : ℂ) := sub_eq_zero.mp hcast
    have : 1 = n := by exact_mod_cast this
    omega
  have hmul : z ^ (n + 1) - 2 * z ^ n + 1 = 0 := by
    have hgeom : (z - 1) * ∑ i ∈ Finset.range n, z ^ i = z ^ n - 1 := by
      rw [mul_comm, geom_sum_mul]
    have h0 : (z - 1) * (z ^ n - ∑ i ∈ Finset.range n, z ^ i) = 0 := by
      rw [hz, mul_zero]
    rw [mul_sub, hgeom] at h0
    linear_combination h0
  set w : ℂ := z⁻¹
  have hw_eq : 2 * w - 1 = w ^ (n + 1) := by
    have hw0 : w ≠ 0 := inv_ne_zero hz0
    have hdiv : (z ^ (n + 1) - 2 * z ^ n + 1) * w ^ (n + 1) = 0 := by
      rw [hmul, zero_mul]
    have hzw : z * w = 1 := mul_inv_cancel₀ hz0
    have h1 : z ^ (n + 1) * w ^ (n + 1) = 1 := by
      rw [← mul_pow, hzw, one_pow]
    have h2 : z ^ n * w ^ (n + 1) = w := by
      rw [pow_succ, ← mul_assoc, ← mul_pow, hzw, one_pow, one_mul]
    linear_combination -hdiv + h1 - 2 * h2
  have hnorm_w : ‖2 * w - 1‖ = ‖w‖ ^ (n + 1) := by
    rw [hw_eq, norm_pow]
  have hw_pos : 0 < ‖w‖ := by
    rw [norm_inv]
    positivity
  have hcw_le : c⁻¹ ≤ ‖w‖ := by
    rw [norm_inv]
    exact inv_anti₀ hz_norm_pos hz_le_c
  have hw_le_one : ‖w‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hge
  rcases eq_or_lt_of_le hcw_le with heq | hlt
  · have hcc : (c⁻¹) ^ (n + 1) = 2 * c⁻¹ - 1 := by
      have hcmul : c ^ (n + 1) - 2 * c ^ n + 1 = 0 := by
        have hgeom : (c - 1) * ∑ i ∈ Finset.range n, c ^ i = c ^ n - 1 := by
          rw [mul_comm, geom_sum_mul]
        have h0 : (c - 1) * (c ^ n - ∑ i ∈ Finset.range n, c ^ i) = 0 := by
          rw [sub_eq_zero.mpr hceq, mul_zero]
        rw [mul_sub, hgeom] at h0
        rw [pow_succ']
        linarith
      have hc0 : c ≠ 0 := ne_of_gt hc_pos
      have hdiv : (c ^ (n + 1) - 2 * c ^ n + 1) * (c⁻¹) ^ (n + 1) = 0 := by
        rw [hcmul, zero_mul]
      have h1 : c ^ (n + 1) * (c⁻¹) ^ (n + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hc0, one_pow]
      have h2 : c ^ n * (c⁻¹) ^ (n + 1) = c⁻¹ := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc0, one_pow, one_mul]
      linarith
    have hnorm_eq : ‖2 * w - 1‖ = 2 * ‖w‖ - 1 := by
      rw [hnorm_w, ← heq, hcc]
    have hw_real := real_eq_of_norm_two_mul_sub_one hnorm_eq
    have hz_eq_c : z = (c : ℂ) := by
      calc
        z = w⁻¹ := (inv_inv z).symm
        _ = ((‖w‖ : ℂ))⁻¹ := by conv_lhs => rw [hw_real]
        _ = (c : ℂ) := by
          rw [← heq]
          push_cast
          rw [inv_inv]
    exact hzne hz_eq_c
  · rcases eq_or_lt_of_le hw_le_one with hw1 | hw_lt1
    · have hsq : ‖2 * w - 1‖ ^ 2 = 1 := by
        rw [hnorm_w, hw1, one_pow, one_pow]
      rw [complex_two_mul_sub_one_sq, hw1] at hsq
      have hre : w.re = 1 := by linarith
      have him : w.im = 0 := by
        have hns : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          ring
        rw [hw1, hre] at hns
        have : w.im ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp this
      have hw_one : w = 1 := Complex.ext hre him
      have hz_one : z = 1 := by
        calc
          z = w⁻¹ := (inv_inv z).symm
          _ = 1 := by rw [hw_one, inv_one]
      exact hz_ne_one hz_one
    · have hsum_gt : 1 < ∑ i ∈ Finset.range n, ‖w‖ ^ (i + 1) := by
        rw [← hcsum]
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        · exact pow_le_pow_left₀ (by positivity) (le_of_lt hlt) (i + 1)
        · simpa using hlt
      have hpos_prod : 0 < 2 * ‖w‖ - 1 - ‖w‖ ^ (n + 1) := by
        rw [factor_two_sub_one_sub_pow]
        exact mul_pos (sub_pos.mpr hw_lt1) (sub_pos.mpr hsum_gt)
      have hrev_tri : 2 * ‖w‖ - 1 ≤ ‖2 * w - 1‖ := by
        have htri := norm_add_le (2 * w - 1) 1
        have h2w : 2 * w - 1 + 1 = 2 * w := by ring
        rw [h2w, norm_mul, Complex.norm_ofNat, norm_one] at htri
        linarith
      linarith
