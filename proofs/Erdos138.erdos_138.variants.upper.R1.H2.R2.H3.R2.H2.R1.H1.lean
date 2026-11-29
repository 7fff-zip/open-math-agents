import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2_H2_R1
import Mathlib

/-!
# Polynomial recurrence for squares (Heilbronn's theorem with polynomial bound)

We prove `OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2_H2_R1.H1`:
for every real `α` and every integer `Q ≥ 1`, there exist `1 ≤ r ≤ Q ^ (2 ^ (2 ^ 4))`
and `n : ℤ` such that `|α * r ^ 2 - n| ≤ Q⁻¹`.

For `Q = 1`, `r = 1` and `n = round α` suffice immediately.
For `Q ≥ 2`, we use a self-contained Fejér kernel and van der Corput differencing argument:
1. If `|α * r ^ 2 - round (α * r ^ 2)| > Q⁻¹` for every `r ∈ {1, ..., R}`, then evaluating
   the Fejér kernel of order `H = Q ^ 2` at `α * r ^ 2` forces a harmonic `1 ≤ h < H` with
   `‖∑ r ∈ Icc 1 R, e (h * α * r ^ 2)‖ ≥ R / (4 * H)`.
2. Applying Cauchy–Schwarz (van der Corput differencing) with shift `D = 64 * H ^ 2` and
   `R = 2 * H * D ^ 2 * Q = 8192 * Q ^ 11 ≤ Q ^ 24 ≤ Q ^ (2 ^ 16)` yields a shift `1 ≤ d < D`
   whose linear geometric sum exceeds `H * D * Q`, whence `|(2 * h * d * α) - round (2 * h * d * α)| ≤ (2 * H * D * Q)⁻¹`.
3. Setting `r = 2 * h * d ≤ 2 * H * D ≤ Q ^ 13 ≤ Q ^ (2 ^ 16)` and `n = r * round (r * α)`
   gives `|α * r ^ 2 - n| ≤ r * (2 * H * D * Q)⁻¹ ≤ Q⁻¹`.
-/

namespace Erdos138SquaresRecurrence

open Finset
open scoped BigOperators

/-- Unimodular complex exponential `e(x) = exp(2π i x)`. -/
private noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * x) * Complex.I)

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma e_zero : e 0 = 1 := by
  simp [e]

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  rw [e, e, e, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma e_nat_mul (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = (e x) ^ n := by
  rw [e, e, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma e_int (m : ℤ) : e (m : ℝ) = 1 := by
  rw [e]
  have h : (↑(2 * Real.pi * (m : ℝ)) * Complex.I : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I m

private lemma e_sub_int (x : ℝ) (m : ℤ) : e (x - (m : ℝ)) = e x := by
  have h : e x = e (x - (m : ℝ)) * e (m : ℝ) := by
    rw [← e_add]
    congr 1
    ring
  rw [h, e_int, mul_one]

private lemma conj_e (x : ℝ) : starRingEnd ℂ (e x) = e (-x) := by
  rw [e, e, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma mul_conj_e (x y : ℝ) : e x * starRingEnd ℂ (e y) = e (x - y) := by
  rw [conj_e, ← e_add, sub_eq_add_neg]

private lemma norm_sq_eq_re_mul_conj (z : ℂ) : ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma norm_add_sq_complex (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (w * starRingEnd ℂ z).re := by
  rw [norm_sq_eq_re_mul_conj, norm_sq_eq_re_mul_conj, norm_sq_eq_re_mul_conj]
  have hconj : (z * starRingEnd ℂ w).re = (w * starRingEnd ℂ z).re := by
    rw [← Complex.conj_re (w * starRingEnd ℂ z)]
    simp [mul_comm]
  have hexp : (z + w) * starRingEnd ℂ (z + w) =
      z * starRingEnd ℂ z + w * starRingEnd ℂ w + z * starRingEnd ℂ w + w * starRingEnd ℂ z := by
    rw [map_add]
    ring
  rw [hexp]
  simp only [Complex.add_re]
  linarith

/-- Lower bound `4 * |t - round t| ≤ ‖e t - 1‖`. -/
private lemma four_mul_dist_le_norm_e_sub_one (t : ℝ) :
    4 * |t - (round t : ℝ)| ≤ ‖e t - 1‖ := by
  set u : ℝ := t - (round t : ℝ) with hu_def
  have heu : e t = e u := (e_sub_int t (round t)).symm
  rw [heu]
  have hsq : ‖e u - 1‖ ^ 2 = 4 * Real.sin (Real.pi * u) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      e, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have h1 : Real.sin (2 * Real.pi * u) ^ 2 + Real.cos (2 * Real.pi * u) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (2 * Real.pi * u)
    have h2 : Real.cos (2 * Real.pi * u) = 2 * Real.cos (Real.pi * u) ^ 2 - 1 := by
      have := Real.cos_two_mul (Real.pi * u)
      simpa [mul_assoc] using this
    have h3 : Real.sin (Real.pi * u) ^ 2 + Real.cos (Real.pi * u) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (Real.pi * u)
    nlinarith
  have hnorm_eq : ‖e u - 1‖ = 2 * |Real.sin (Real.pi * u)| := by
    have h1 : ‖e u - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * u)|) ^ 2 := by
      rw [hsq, mul_pow, sq_abs]
      ring
    have h2 : 0 ≤ ‖e u - 1‖ := norm_nonneg _
    have h3 : 0 ≤ 2 * |Real.sin (Real.pi * u)| := by positivity
    nlinarith
  rw [hnorm_eq]
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round t
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_abs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    rcases le_total 0 u with hu0 | hu0
    · have hu_half : u ≤ 1 / 2 := by rw [← abs_of_nonneg hu0]; exact hu_le
      rw [abs_of_nonneg hu0, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    · have hneg : 0 ≤ -u := by linarith
      have hneg_le : -u ≤ 1 / 2 := by rw [← abs_of_nonpos hu0]; exact hu_le
      have hsin_nn : 0 ≤ Real.sin (Real.pi * (-u)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
      rw [abs_of_nonpos hu0]
      have heq : Real.sin (Real.pi * u) = -Real.sin (Real.pi * (-u)) := by
        rw [mul_neg, Real.sin_neg, neg_neg]
      rw [heq, abs_neg, abs_of_nonneg hsin_nn]
  rw [hsin_abs]
  have hle : 2 / Real.pi * (Real.pi * |u|) ≤ Real.sin (Real.pi * |u|) :=
    Real.mul_le_sin (by positivity) (by nlinarith)
  have hsimp : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by
    field_simp [hpi.ne']
  linarith

/-- Geometric sum bound for unimodular exponential sums. -/
private lemma norm_geom_sum_e_le {t δ : ℝ} (hδ : 0 < δ) (hdist : δ ≤ |t - (round t : ℝ)|)
    (N : ℕ) :
    ‖∑ k ∈ range N, e ((k : ℝ) * t)‖ ≤ (2 * δ)⁻¹ := by
  have hsum : ∑ k ∈ range N, e ((k : ℝ) * t) = ∑ k ∈ range N, (e t) ^ k := by
    refine Finset.sum_congr rfl fun k _ => e_nat_mul k t
  rw [hsum]
  have h4δ : 4 * δ ≤ ‖e t - 1‖ :=
    le_trans (by linarith) (four_mul_dist_le_norm_e_sub_one t)
  have hne : e t ≠ 1 := by
    intro heq
    rw [heq, sub_self, norm_zero] at h4δ
    linarith
  rw [geom_sum_eq hne, norm_div]
  have hnum : ‖(e t) ^ N - 1‖ ≤ 2 := by
    calc ‖(e t) ^ N - 1‖ ≤ ‖(e t) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖e t‖ ^ N + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [norm_e, one_pow]; norm_num
  have hdiv : ‖(e t) ^ N - 1‖ / ‖e t - 1‖ ≤ 2 / (4 * δ) := by
    calc ‖(e t) ^ N - 1‖ / ‖e t - 1‖ ≤ 2 / ‖e t - 1‖ :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 2 / (4 * δ) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h4δ
  have h24 : (2 : ℝ) / (4 * δ) = (2 * δ)⁻¹ := by
    field_simp [hδ.ne']
    ring
  linarith

/-- Expansion of the unnormalized Fejér kernel `‖∑_{k < H} e(k t)‖ ^ 2`. -/
private lemma fejer_expand (H : ℕ) (t : ℝ) :
    ‖∑ k ∈ range H, e ((k : ℝ) * t)‖ ^ 2 =
      (H : ℝ) + 2 * ∑ h ∈ Icc 1 (H - 1), ((H - h : ℕ) : ℝ) * (e ((h : ℝ) * t)).re := by
  induction H with
  | zero =>
    simp
  | succ H ih =>
    rw [Finset.sum_range_succ, norm_add_sq_complex, ih, norm_e, one_pow]
    have hcross : (e ((H : ℝ) * t) * starRingEnd ℂ (∑ k ∈ range H, e ((k : ℝ) * t))).re =
        ∑ h ∈ Icc 1 H, (e ((h : ℝ) * t)).re := by
      rw [map_sum, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_bij (fun k _ => H - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_range] at hk₁ hk₂
        omega
      · intro h hh
        rw [Finset.mem_Icc] at hh
        refine ⟨H - h, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [mul_conj_e]
        congr 2
        have hsub : ((H - k : ℕ) : ℝ) = (H : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hk)
        rw [hsub]
        ring
    rw [hcross]
    rcases H with _ | H
    · simp
    · have hIcc : Icc 1 (H + 1) = insert (H + 1) (Icc 1 H) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : H + 1 ∉ Icc 1 H := by
        simp only [Finset.mem_Icc]
        omega
      have htsub : H + 1 + 1 - 1 = H + 1 := by omega
      have htsub' : H + 1 - 1 = H := by omega
      rw [htsub, htsub', hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
      have hsum_add : ∑ h ∈ Icc 1 H, (((H + 1 + 1 - h : ℕ) : ℝ) * (e ((h : ℝ) * t)).re) =
          (∑ h ∈ Icc 1 H, ((H + 1 - h : ℕ) : ℝ) * (e ((h : ℝ) * t)).re) +
          ∑ h ∈ Icc 1 H, (e ((h : ℝ) * t)).re := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h hh => ?_
        rw [Finset.mem_Icc] at hh
        have hcast : ((H + 1 + 1 - h : ℕ) : ℝ) = ((H + 1 - h : ℕ) : ℝ) + 1 := by
          have : H + 1 + 1 - h = (H + 1 - h) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        rw [hcast]
        ring
      rw [hsum_add]
      have hlast : ((H + 1 + 1 - (H + 1) : ℕ) : ℝ) = 1 := by
        have : H + 1 + 1 - (H + 1) = 1 := by omega
        rw [this, Nat.cast_one]
      rw [hlast]
      push_cast
      ring

/-- Off-diagonal correlation bound in van der Corput differencing. -/
private lemma off_diag_bound {α δ : ℝ} {h D R j k : ℕ}
    (hδ : 0 < δ) (hDR : D ≤ R) (hjk : j < k) (hkD : k < D)
    (hdist : δ ≤ |(2 * (h : ℝ) * ((k - j : ℕ) : ℝ) * α) -
      (round (2 * (h : ℝ) * ((k - j : ℕ) : ℝ) * α) : ℝ)|) :
    let a : ℕ → ℂ := fun r => if 1 ≤ r ∧ r ≤ R then e ((h : ℝ) * α * (r : ℝ) ^ 2) else 0
    (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re ≤ (2 * δ)⁻¹ := by
  intro a
  set d : ℕ := k - j with hd_def
  have hd_pos : 1 ≤ d := by omega
  have hd_lt : d < D := by omega
  have hsub : Icc (k + 1) (j + R) ⊆ Icc 1 (R + D - 1) := by
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    omega
  have hsum_eq : ∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k)) =
      ∑ m ∈ Icc (k + 1) (j + R), a (m - j) * starRingEnd ℂ (a (m - k)) := by
    refine (Finset.sum_subset hsub ?_).symm
    intro m hm hnot
    rw [Finset.mem_Icc] at hm hnot
    have hcase : m ≤ k ∨ j + R < m := by omega
    rcases hcase with hmk | hmj
    · have ha0 : a (m - k) = 0 := by
        simp only [a]
        rw [if_neg]
        omega
      simp [ha0]
    · have ha0 : a (m - j) = 0 := by
        simp only [a]
        rw [if_neg]
        omega
      simp [ha0]
  rw [hsum_eq]
  set t : ℝ := 2 * (h : ℝ) * (d : ℝ) * α with ht_def
  set c : ℂ := e ((h : ℝ) * α * ((d : ℝ) ^ 2 + 2 * (d : ℝ))) with hc_def
  have hgeom : ∑ m ∈ Icc (k + 1) (j + R), a (m - j) * starRingEnd ℂ (a (m - k)) =
      c * ∑ i ∈ range (R - d), e ((i : ℝ) * t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m - (k + 1)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      refine ⟨k + 1 + i, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hmj_cond : 1 ≤ m - j ∧ m - j ≤ R := by omega
      have hmk_cond : 1 ≤ m - k ∧ m - k ≤ R := by omega
      simp only [a, if_pos hmj_cond, if_pos hmk_cond]
      rw [mul_conj_e, hc_def, ← e_add]
      congr 1
      have hmk_eq : ((m - k : ℕ) : ℝ) = ((m - (k + 1) : ℕ) : ℝ) + 1 := by
        have : m - k = (m - (k + 1)) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      have hmj_eq : ((m - j : ℕ) : ℝ) = ((m - (k + 1) : ℕ) : ℝ) + 1 + (d : ℝ) := by
        have : m - j = (m - (k + 1)) + 1 + d := by omega
        rw [this]
        push_cast
        ring
      rw [hmj_eq, hmk_eq, ht_def]
      ring
  rw [hgeom]
  calc (c * ∑ i ∈ range (R - d), e ((i : ℝ) * t)).re
      ≤ ‖c * ∑ i ∈ range (R - d), e ((i : ℝ) * t)‖ := Complex.re_le_norm _
    _ = ‖c‖ * ‖∑ i ∈ range (R - d), e ((i : ℝ) * t)‖ := norm_mul _ _
    _ = ‖∑ i ∈ range (R - d), e ((i : ℝ) * t)‖ := by rw [hc_def, norm_e, one_mul]
    _ ≤ (2 * δ)⁻¹ := norm_geom_sum_e_le hδ hdist (R - d)

/-- Diagonal correlation identity in van der Corput differencing. -/
private lemma diag_eq {α : ℝ} {h D R j : ℕ} (hjD : j < D) :
    let a : ℕ → ℂ := fun r => if 1 ≤ r ∧ r ≤ R then e ((h : ℝ) * α * (r : ℝ) ^ 2) else 0
    (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - j))).re = (R : ℝ) := by
  intro a
  have hsub : Icc (j + 1) (j + R) ⊆ Icc 1 (R + D - 1) := by
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    omega
  have hsum_eq : ∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - j)) =
      ∑ m ∈ Icc (j + 1) (j + R), (1 : ℂ) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      have hcond : 1 ≤ m - j ∧ m - j ≤ R := by omega
      simp only [a, if_pos hcond, mul_conj_e, sub_self, e_zero]
    · intro m hm hnot
      rw [Finset.mem_Icc] at hm hnot
      have ha0 : a (m - j) = 0 := by
        simp only [a]
        rw [if_neg]
        omega
      simp [ha0]
  rw [hsum_eq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have hcard : j + R + 1 - (j + 1) = R := by omega
  rw [hcard, Complex.natCast_re]

/-- Shifted sum identity for the supported sequence `a`. -/
private lemma shifted_sum_eq {α : ℝ} {h D R j : ℕ} (hjD : j < D) :
    let a : ℕ → ℂ := fun r => if 1 ≤ r ∧ r ≤ R then e ((h : ℝ) * α * (r : ℝ) ^ 2) else 0
    ∑ m ∈ Icc 1 (R + D - 1), a (m - j) = ∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2) := by
  intro a
  have hsub : Icc (j + 1) (j + R) ⊆ Icc 1 (R + D - 1) := by
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun m _ => m - j) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      refine ⟨r + j, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hcond : 1 ≤ m - j ∧ m - j ≤ R := by omega
      simp only [a, if_pos hcond]
  · intro m hm hnot
    rw [Finset.mem_Icc] at hm hnot
    simp only [a]
    rw [if_neg]
    omega

/-- Cauchy–Schwarz for a real sum over a finite set. -/
private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp only [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Van der Corput inequality for the quadratic exponential sum. -/
private lemma van_der_corput_bound {α δ : ℝ} {h D R : ℕ}
    (hδ : 0 < δ) (hD : 1 ≤ D) (hDR : D ≤ R)
    (hdist : ∀ d ∈ Icc 1 (D - 1),
      δ ≤ |(2 * (h : ℝ) * (d : ℝ) * α) - (round (2 * (h : ℝ) * (d : ℝ) * α) : ℝ)|) :
    ((D : ℝ) * ‖∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)‖) ^ 2 ≤
      ((R + D : ℕ) : ℝ) * ((D : ℝ) * (R : ℝ) + (D : ℝ) ^ 2 * (2 * δ)⁻¹) := by
  set S : ℂ := ∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2) with hS_def
  set a : ℕ → ℂ := fun r => if 1 ≤ r ∧ r ≤ R then e ((h : ℝ) * α * (r : ℝ) ^ 2) else 0
  have hDS : (D : ℂ) * S = ∑ m ∈ Icc 1 (R + D - 1), ∑ j ∈ range D, a (m - j) := by
    rw [Finset.sum_comm]
    have hterm : ∀ j ∈ range D, ∑ m ∈ Icc 1 (R + D - 1), a (m - j) = S :=
      fun j hj => shifted_sum_eq (Finset.mem_range.mp hj)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hnorm_DS : (D : ℝ) * ‖S‖ = ‖∑ m ∈ Icc 1 (R + D - 1), ∑ j ∈ range D, a (m - j)‖ := by
    rw [← hDS, norm_mul, Complex.norm_natCast]
  have hcs : ((D : ℝ) * ‖S‖) ^ 2 ≤
      ((Icc 1 (R + D - 1)).card : ℝ) *
        ∑ m ∈ Icc 1 (R + D - 1), ‖∑ j ∈ range D, a (m - j)‖ ^ 2 := by
    rw [hnorm_DS]
    calc ‖∑ m ∈ Icc 1 (R + D - 1), ∑ j ∈ range D, a (m - j)‖ ^ 2
        ≤ (∑ m ∈ Icc 1 (R + D - 1), ‖∑ j ∈ range D, a (m - j)‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ ((Icc 1 (R + D - 1)).card : ℝ) *
            ∑ m ∈ Icc 1 (R + D - 1), ‖∑ j ∈ range D, a (m - j)‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq _ _
  have hcard_le : ((Icc 1 (R + D - 1)).card : ℝ) ≤ ((R + D : ℕ) : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (show R + D - 1 + 1 - 1 ≤ R + D by omega)
  have hexpand : ∑ m ∈ Icc 1 (R + D - 1), ‖∑ j ∈ range D, a (m - j)‖ ^ 2 =
      ∑ j ∈ range D, ∑ k ∈ range D,
        (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re := by
    have hinner : ∀ m ∈ Icc 1 (R + D - 1),
        ‖∑ j ∈ range D, a (m - j)‖ ^ 2 =
          ∑ j ∈ range D, ∑ k ∈ range D, (a (m - j) * starRingEnd ℂ (a (m - k))).re := by
      intro m _
      rw [norm_sq_eq_re_mul_conj, map_sum, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_congr rfl hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_sum]
  have hdouble_le :
      ∑ j ∈ range D, ∑ k ∈ range D,
        (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re ≤
      (D : ℝ) * (R : ℝ) + (D : ℝ) ^ 2 * (2 * δ)⁻¹ := by
    have hrow : ∀ j ∈ range D,
        ∑ k ∈ range D,
          (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re ≤
        (R : ℝ) + (D : ℝ) * (2 * δ)⁻¹ := by
      intro j hj
      have hjD : j < D := Finset.mem_range.mp hj
      have hterm : ∀ k ∈ range D,
          (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re ≤
            if k = j then (R : ℝ) else (2 * δ)⁻¹ := by
        intro k hk
        have hkD : k < D := Finset.mem_range.mp hk
        by_cases hkj : k = j
        · subst hkj
          rw [if_pos rfl]
          exact le_of_eq (diag_eq hjD)
        · rw [if_neg hkj]
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · have hsym : (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re =
                (∑ m ∈ Icc 1 (R + D - 1), a (m - k) * starRingEnd ℂ (a (m - j))).re := by
              rw [← Complex.conj_re]
              congr 1
              rw [map_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              simp [mul_comm]
            rw [hsym]
            exact off_diag_bound hδ hDR hlt hjD (hdist (j - k) (Finset.mem_Icc.mpr (by omega)))
          · exact off_diag_bound hδ hDR hgt hkD (hdist (k - j) (Finset.mem_Icc.mpr (by omega)))
      calc ∑ k ∈ range D,
              (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re
          ≤ ∑ k ∈ range D, (if k = j then (R : ℝ) else (2 * δ)⁻¹) := Finset.sum_le_sum hterm
        _ ≤ ∑ k ∈ range D, ((if k = j then (R : ℝ) else 0) + (2 * δ)⁻¹) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · exact le_add_of_nonneg_right (by positivity)
          · simp
        _ = (R : ℝ) + (D : ℝ) * (2 * δ)⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (range D) j, if_pos hj,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ∑ j ∈ range D, ∑ k ∈ range D,
            (∑ m ∈ Icc 1 (R + D - 1), a (m - j) * starRingEnd ℂ (a (m - k))).re
        ≤ ∑ _j ∈ range D, ((R : ℝ) + (D : ℝ) * (2 * δ)⁻¹) := Finset.sum_le_sum hrow
      _ = (D : ℝ) * ((R : ℝ) + (D : ℝ) * (2 * δ)⁻¹) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (D : ℝ) * (R : ℝ) + (D : ℝ) ^ 2 * (2 * δ)⁻¹ := by ring
  have hsum_nonneg : 0 ≤ ∑ m ∈ Icc 1 (R + D - 1), ‖∑ j ∈ range D, a (m - j)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ((D : ℝ) * ‖S‖) ^ 2
      ≤ ((Icc 1 (R + D - 1)).card : ℝ) *
          ∑ m ∈ Icc 1 (R + D - 1), ‖∑ j ∈ range D, a (m - j)‖ ^ 2 := hcs
    _ ≤ ((R + D : ℕ) : ℝ) *
          ∑ m ∈ Icc 1 (R + D - 1), ‖∑ j ∈ range D, a (m - j)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_le hsum_nonneg
    _ ≤ ((R + D : ℕ) : ℝ) * ((D : ℝ) * (R : ℝ) + (D : ℝ) ^ 2 * (2 * δ)⁻¹) := by
        rw [hexpand]
        exact mul_le_mul_of_nonneg_left hdouble_le (by positivity)

end Erdos138SquaresRecurrence

open Finset Erdos138SquaresRecurrence
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2_H2_R1.H1 := by
  intro α Q hQ
  rcases eq_or_lt_of_le hQ with rfl | hQ2
  · refine ⟨1, round α, le_rfl, by norm_num, ?_⟩
    have h := abs_sub_round α
    simp only [Nat.cast_one, one_pow, mul_one, inv_one]
    linarith
  have hQ_ge2 : 2 ≤ Q := hQ2
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  set H : ℕ := Q ^ 2 with hH_def
  set D : ℕ := 64 * H ^ 2 with hD_def
  set R : ℕ := 2 * H * D ^ 2 * Q with hR_def
  have hH_ge4 : 4 ≤ H := by
    rw [hH_def]
    nlinarith
  have hD_ge1 : 1 ≤ D := by
    rw [hD_def]
    nlinarith
  have hDR : D ≤ R := by
    rw [hR_def]
    have h1 : 1 ≤ 2 * H * D * Q :=
      Nat.mul_pos (Nat.mul_pos (by omega : 0 < 2 * H) hD_ge1) (by omega : 0 < Q)
    calc D = D * 1 := (mul_one D).symm
      _ ≤ D * (2 * H * D * Q) := Nat.mul_le_mul_left D h1
      _ = 2 * H * D ^ 2 * Q := by ring
  have hR_le : R ≤ Q ^ (2 ^ (2 ^ 4)) := by
    have hR_eq : R = 8192 * Q ^ 11 := by
      rw [hR_def, hD_def, hH_def]
      ring
    have h8192 : 8192 ≤ Q ^ 13 := by
      calc 8192 = 2 ^ 13 := by norm_num
        _ ≤ Q ^ 13 := Nat.pow_le_pow_left hQ_ge2 13
    have h24 : 24 ≤ 2 ^ (2 ^ 4) := by norm_num
    calc R = 8192 * Q ^ 11 := hR_eq
      _ ≤ Q ^ 13 * Q ^ 11 := Nat.mul_le_mul_right _ h8192
      _ = Q ^ 24 := by rw [← pow_add]
      _ ≤ Q ^ (2 ^ (2 ^ 4)) := Nat.pow_le_pow_right (by omega) h24
  have h2HD_le : 2 * H * D ≤ Q ^ (2 ^ (2 ^ 4)) := by
    have hDQ : 1 ≤ D * Q := by nlinarith only [hD_ge1, hQ_ge2]
    calc 2 * H * D = (2 * H * D) * 1 := (mul_one _).symm
      _ ≤ (2 * H * D) * (D * Q) := Nat.mul_le_mul_left _ hDQ
      _ = R := by rw [hR_def]; ring
      _ ≤ Q ^ (2 ^ (2 ^ 4)) := hR_le
  by_contra hnone
  push Not at hnone
  -- Step 1: Fejér kernel upper bound gives a large harmonic `h ∈ Icc 1 (H - 1)`
  have hfejer_ub : ∀ r ∈ Icc 1 R,
      ‖∑ k ∈ range H, e ((k : ℝ) * (α * (r : ℝ) ^ 2))‖ ^ 2 ≤ (H : ℝ) / 4 := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hdist : (Q : ℝ)⁻¹ ≤ |α * (r : ℝ) ^ 2 - (round (α * (r : ℝ) ^ 2) : ℝ)| :=
      le_of_lt (hnone r (round (α * (r : ℝ) ^ 2)) hr.1 (le_trans hr.2 hR_le))
    have hg := norm_geom_sum_e_le (inv_pos.mpr hQR_pos) hdist H
    have hsq : ‖∑ k ∈ range H, e ((k : ℝ) * (α * (r : ℝ) ^ 2))‖ ^ 2 ≤ ((2 * (Q : ℝ)⁻¹)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hg 2
    have hval : ((2 * (Q : ℝ)⁻¹)⁻¹) ^ 2 = (H : ℝ) / 4 := by
      rw [hH_def]
      push_cast
      field_simp [hQR_pos.ne']
      ring
    linarith
  have hsum_ub : ∑ r ∈ Icc 1 R, ‖∑ k ∈ range H, e ((k : ℝ) * (α * (r : ℝ) ^ 2))‖ ^ 2 ≤
      (R : ℝ) * (H : ℝ) / 4 := by
    calc ∑ r ∈ Icc 1 R, ‖∑ k ∈ range H, e ((k : ℝ) * (α * (r : ℝ) ^ 2))‖ ^ 2
        ≤ ∑ _r ∈ Icc 1 R, ((H : ℝ) / 4) := Finset.sum_le_sum hfejer_ub
      _ = (R : ℝ) * ((H : ℝ) / 4) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : R + 1 - 1 = R := by omega
          rw [this]
      _ = (R : ℝ) * (H : ℝ) / 4 := by ring
  have hsum_id : ∑ r ∈ Icc 1 R, ‖∑ k ∈ range H, e ((k : ℝ) * (α * (r : ℝ) ^ 2))‖ ^ 2 =
      (R : ℝ) * (H : ℝ) +
        2 * ∑ h ∈ Icc 1 (H - 1),
          ((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)).re := by
    have hterm : ∀ r ∈ Icc 1 R,
        ‖∑ k ∈ range H, e ((k : ℝ) * (α * (r : ℝ) ^ 2))‖ ^ 2 =
          (H : ℝ) + 2 * ∑ h ∈ Icc 1 (H - 1),
            ((H - h : ℕ) : ℝ) * (e ((h : ℝ) * α * (r : ℝ) ^ 2)).re := by
      intro r _
      rw [fejer_expand]
      congr 2
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [mul_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul]
    have hRcard : R + 1 - 1 = R := by omega
    rw [hRcard, ← Finset.mul_sum, Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.mul_sum, Complex.re_sum]
  have hexists_h : ∃ h ∈ Icc 1 (H - 1),
      (R : ℝ) / (4 * (H : ℝ)) ≤ ‖∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)‖ := by
    by_contra hsmall
    push Not at hsmall
    have hHR_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hRR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hneg_bound :
        - (2 * ∑ h ∈ Icc 1 (H - 1),
          ((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)).re) ≤
        (R : ℝ) * (H : ℝ) / 2 := by
      have h1 : ∀ h ∈ Icc 1 (H - 1),
          - (((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)).re) ≤
          (H : ℝ) * ((R : ℝ) / (4 * (H : ℝ))) := by
        intro h hh
        have hre : - (∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)).re ≤
            ‖∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)‖ := by
          have := Complex.re_le_norm (- ∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2))
          simpa using this
        have hHh : ((H - h : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H h
        have hnorm_lt := le_of_lt (hsmall h hh)
        have hnonneg : (0 : ℝ) ≤ ((H - h : ℕ) : ℝ) := Nat.cast_nonneg _
        calc - (((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)).re)
            = ((H - h : ℕ) : ℝ) * (- (∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)).re) := by ring
          _ ≤ ((H - h : ℕ) : ℝ) * ‖∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)‖ :=
              mul_le_mul_of_nonneg_left hre hnonneg
          _ ≤ (H : ℝ) * ((R : ℝ) / (4 * (H : ℝ))) :=
              mul_le_mul hHh hnorm_lt (norm_nonneg _) (le_of_lt hHR_pos)
      calc - (2 * ∑ h ∈ Icc 1 (H - 1),
              ((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)).re)
          = 2 * ∑ h ∈ Icc 1 (H - 1),
              (- (((H - h : ℕ) : ℝ) * (∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)).re)) := by
            rw [Finset.sum_neg_distrib]; ring
        _ ≤ 2 * ∑ _h ∈ Icc 1 (H - 1), ((H : ℝ) * ((R : ℝ) / (4 * (H : ℝ)))) := by
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) (by norm_num)
        _ = 2 * (((H - 1 : ℕ) : ℝ) * ((H : ℝ) * ((R : ℝ) / (4 * (H : ℝ))))) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : H - 1 + 1 - 1 = H - 1 := by omega
            rw [this]
        _ ≤ 2 * ((H : ℝ) * ((H : ℝ) * ((R : ℝ) / (4 * (H : ℝ))))) := by
            have hH1 : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
            have hfac : 0 ≤ (H : ℝ) * ((R : ℝ) / (4 * (H : ℝ))) := by positivity
            nlinarith
        _ = (R : ℝ) * (H : ℝ) / 2 := by
            field_simp [hHR_pos.ne']
            ring
    have hRH_pos : 0 < (R : ℝ) * (H : ℝ) := mul_pos hRR_pos hHR_pos
    linarith only [hsum_ub, hsum_id, hneg_bound, hRH_pos]
  -- Step 2: Apply van der Corput differencing to this harmonic `h`
  obtain ⟨h, hh, hS_lb⟩ := hexists_h
  rw [Finset.mem_Icc] at hh
  set δ : ℝ := (2 * (H : ℝ) * (D : ℝ) * (Q : ℝ))⁻¹ with hδ_def
  have hHR_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hDR_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hRR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hδ_pos : 0 < δ := by positivity
  have hdist_d : ∀ d ∈ Icc 1 (D - 1),
      δ ≤ |(2 * (h : ℝ) * (d : ℝ) * α) - (round (2 * (h : ℝ) * (d : ℝ) * α) : ℝ)| := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    by_contra hlt
    push Not at hlt
    set r₀ : ℕ := 2 * h * d with hr₀_def
    set m₀ : ℤ := round (2 * (h : ℝ) * (d : ℝ) * α) with hm₀_def
    have hr₀_ge1 : 1 ≤ r₀ := by
      rw [hr₀_def]
      nlinarith only [hh.1, hd.1]
    have hr₀_le_2HD : r₀ ≤ 2 * H * D := by
      rw [hr₀_def]
      have hh' : h ≤ H := by omega
      have hd' : d ≤ D := by omega
      nlinarith only [hh', hd']
    have hr₀_le : r₀ ≤ Q ^ (2 ^ (2 ^ 4)) := le_trans hr₀_le_2HD h2HD_le
    have hbad := hnone r₀ ((r₀ : ℤ) * m₀) hr₀_ge1 hr₀_le
    have hgood : |α * (r₀ : ℝ) ^ 2 - (((r₀ : ℤ) * m₀ : ℤ) : ℝ)| ≤ (Q : ℝ)⁻¹ := by
      have hfactor : α * (r₀ : ℝ) ^ 2 - (((r₀ : ℤ) * m₀ : ℤ) : ℝ) =
          (r₀ : ℝ) * (2 * (h : ℝ) * (d : ℝ) * α - (m₀ : ℝ)) := by
        rw [hr₀_def]
        push_cast
        ring
      rw [hfactor, abs_mul, abs_of_nonneg (Nat.cast_nonneg r₀)]
      have hr₀_cast : (r₀ : ℝ) ≤ 2 * (H : ℝ) * (D : ℝ) := by exact_mod_cast hr₀_le_2HD
      calc (r₀ : ℝ) * |2 * (h : ℝ) * (d : ℝ) * α - (m₀ : ℝ)|
          ≤ (2 * (H : ℝ) * (D : ℝ)) * δ :=
            mul_le_mul hr₀_cast (le_of_lt hlt) (abs_nonneg _) (by positivity)
        _ = (Q : ℝ)⁻¹ := by
            rw [hδ_def]
            field_simp [hHR_pos.ne', hDR_pos.ne', hQR_pos.ne']
    linarith only [hbad, hgood]
  have hvdc := van_der_corput_bound hδ_pos hD_ge1 hDR hdist_d
  have hLHS : 4 * (D : ℝ) * (R : ℝ) ^ 2 ≤
      ((D : ℝ) * ‖∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)‖) ^ 2 := by
    have h1 : (D : ℝ) * ((R : ℝ) / (4 * (H : ℝ))) ≤
        (D : ℝ) * ‖∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)‖ :=
      mul_le_mul_of_nonneg_left hS_lb (le_of_lt hDR_pos)
    have h2 : ((D : ℝ) * ((R : ℝ) / (4 * (H : ℝ)))) ^ 2 ≤
        ((D : ℝ) * ‖∑ r ∈ Icc 1 R, e ((h : ℝ) * α * (r : ℝ) ^ 2)‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : ((D : ℝ) * ((R : ℝ) / (4 * (H : ℝ)))) ^ 2 = 4 * (D : ℝ) * (R : ℝ) ^ 2 := by
      have hD_cast : (D : ℝ) = 64 * (H : ℝ) ^ 2 := by exact_mod_cast hD_def
      field_simp [hHR_pos.ne']
      rw [hD_cast]
      ring
    linarith only [h2, h3]
  have hRHS : ((R + D : ℕ) : ℝ) * ((D : ℝ) * (R : ℝ) + (D : ℝ) ^ 2 * (2 * δ)⁻¹) ≤
      3 * (D : ℝ) * (R : ℝ) ^ 2 := by
    have hR_cast : (R : ℝ) = 2 * (H : ℝ) * (D : ℝ) ^ 2 * (Q : ℝ) := by exact_mod_cast hR_def
    have h2δ : (2 * δ)⁻¹ = (H : ℝ) * (D : ℝ) * (Q : ℝ) := by
      rw [hδ_def]
      field_simp [hHR_pos.ne', hDR_pos.ne', hQR_pos.ne']
    have hterm_eq : (D : ℝ) * (R : ℝ) + (D : ℝ) ^ 2 * (2 * δ)⁻¹ = 3 / 2 * ((D : ℝ) * (R : ℝ)) := by
      rw [h2δ, hR_cast]
      ring
    have hRD_le : ((R + D : ℕ) : ℝ) ≤ 2 * (R : ℝ) := by
      push_cast
      have hle : (D : ℝ) ≤ (R : ℝ) := by exact_mod_cast hDR
      linarith only [hle]
    rw [hterm_eq]
    have hDR_nonneg : 0 ≤ 3 / 2 * ((D : ℝ) * (R : ℝ)) := by positivity
    calc ((R + D : ℕ) : ℝ) * (3 / 2 * ((D : ℝ) * (R : ℝ)))
        ≤ (2 * (R : ℝ)) * (3 / 2 * ((D : ℝ) * (R : ℝ))) :=
          mul_le_mul_of_nonneg_right hRD_le hDR_nonneg
      _ = 3 * (D : ℝ) * (R : ℝ) ^ 2 := by ring
  have hDR2_pos : 0 < (D : ℝ) * (R : ℝ) ^ 2 := by positivity
  linarith only [hLHS, hvdc, hRHS, hDR2_pos]
