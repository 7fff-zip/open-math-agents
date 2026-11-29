import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1
import Mathlib

-- Credit: @Acelogic
-- The spectral weights use the odd-cycle representation of Lovász.

/-!
Lovasz's 1979 theorem: the Shannon capacity of an odd cycle is at most the Lovasz number of that
cycle. The witnessing matrix is the cycle circulant. Its Fourier weights are nonnegative, so the
matrix is a sum of squares, and the strong-power bound keeps only the constant mode.
-/

noncomputable section

namespace ShannonOddCycle

open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical
open scoped BigOperators

private abbrev len (k : ℕ) : ℕ := 2 * k + 1

private noncomputable abbrev ccos (k : ℕ) : ℝ :=
  Real.cos (Real.pi / (len k : ℝ))

private noncomputable abbrev theta (k : ℕ) : ℝ :=
  lovaszThetaOddCycle (len k)

private noncomputable def weight (k : ℕ) (r : Fin (len k)) : ℝ :=
  theta k / (len k : ℝ) *
    (1 + Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) / ccos k)

private noncomputable def entry (k : ℕ) (i j : Fin (len k)) : ℝ :=
  if i = j then theta k
  else if (cycleGraph (len k)).Adj i j then theta k / (2 * ccos k)
  else 0

private noncomputable def phi (k : ℕ) (t : Fin (len k) × Bool) (i : Fin (len k)) : ℝ :=
  Real.sqrt (weight k t.1) *
    if t.2 then Real.sin (2 * Real.pi * (t.1.val : ℝ) * (i.val : ℝ) / (len k : ℝ))
    else Real.cos (2 * Real.pi * (t.1.val : ℝ) * (i.val : ℝ) / (len k : ℝ))

private lemma len_ge_three {k : ℕ} (hk : 1 ≤ k) : 3 ≤ len k := by
  have : 3 ≤ 2 * k + 1 := by omega
  simpa [len] using this

private lemma len_ne_zero {k : ℕ} (hk : 1 ≤ k) : len k ≠ 0 := by
  have h3 := len_ge_three hk
  omega

private lemma len_pos_real {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < len k := by
  exact_mod_cast (show 0 < len k from by have := len_ge_three hk; omega)

private lemma ccos_pos {k : ℕ} (hk : 1 ≤ k) : 0 < ccos k := by
  unfold ccos
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · exact lt_trans (neg_lt_zero.mpr (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 2)))
      (div_pos Real.pi_pos (len_pos_real hk))
  · rw [div_lt_div_iff₀ (len_pos_real hk) (by positivity : (0 : ℝ) < 2)]
    have h2 : (2 : ℝ) < len k := by
      have : (2 : ℕ) < len k := by have := len_ge_three hk; omega
      exact_mod_cast this
    nlinarith [Real.pi_pos]

private lemma theta_pos {k : ℕ} (hk : 1 ≤ k) : 0 < theta k := by
  unfold theta lovaszThetaOddCycle
  have hc : 0 < Real.cos (Real.pi / (len k : ℝ)) := by simpa [ccos] using ccos_pos hk
  exact div_pos (mul_pos (len_pos_real hk) hc) (by linarith)

private lemma not_dvd_of_pos_lt {n a : ℕ} (ha : 0 < a) (han : a < n) : ¬ n ∣ a := by
  intro h
  have := Nat.le_of_dvd ha h
  omega

private lemma sum_fin_range_pow {α : Type*} [Semiring α] (n : ℕ) (z : α) :
    ∑ r : Fin n, z ^ r.val = ∑ i ∈ range n, z ^ i := by
  classical
  refine sum_bij (fun r (_ : r ∈ univ) => r.val) ?_ ?_ ?_ ?_
  · intro r _
    exact mem_range.mpr r.isLt
  · intro r _ s _ h
    exact Fin.ext h
  · intro i hi
    exact ⟨⟨i, mem_range.mp hi⟩, mem_univ _, rfl⟩
  · intro _ _
    rfl

private lemma sum_cos_nat (n d : ℕ) (hn : n ≠ 0) :
    ∑ r : Fin n, Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (n : ℝ)) =
      if n ∣ d then (n : ℝ) else 0 := by
  classical
  let ang : ℕ → ℝ := fun t => 2 * Real.pi * (t : ℝ) * (d : ℝ) / (n : ℝ)
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (n : ℂ))
  have hpow : ∀ t : ℕ, ζ ^ t = Complex.exp ((ang t : ℂ) * Complex.I) := by
    intro t
    rw [← Complex.exp_nat_mul]
    apply congrArg Complex.exp
    simp only [ang]
    push_cast
    ring
  have hζ1 : ζ = 1 ↔ n ∣ d := by
    simpa [ζ] using Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := d) (N := n) hn
  have hζn : ζ ^ n = 1 := by
    rw [hpow]
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have harg : (ang n : ℂ) * Complex.I = (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have hr : ang n = 2 * Real.pi * (d : ℝ) := by
        simp only [ang]
        field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn]
      rw [hr]
      push_cast
      ring
    rw [harg]
    simpa using Complex.exp_nat_mul_two_pi_mul_I d
  have hsum : ∑ r : Fin n, Complex.exp ((ang r.val : ℂ) * Complex.I) =
      if n ∣ d then (n : ℂ) else 0 := by
    have hrewrite : ∑ r : Fin n, Complex.exp ((ang r.val : ℂ) * Complex.I) =
        ∑ r : Fin n, ζ ^ r.val := by
      refine sum_congr rfl fun r _ => (hpow r.val).symm
    rw [hrewrite, sum_fin_range_pow]
    by_cases hd : n ∣ d
    · have h1 : ζ = 1 := hζ1.mpr hd
      rw [h1, if_pos hd]
      simp_rw [one_pow]
      rw [sum_const, card_range]
      simp [nsmul_eq_mul]
    · rw [if_neg hd, geom_sum_eq (fun h => hd (hζ1.mp h)), hζn]
      simp
  have hre := congrArg Complex.re hsum
  rw [Complex.re_sum] at hre
  have hterm : ∀ r : Fin n,
      (Complex.exp ((ang r.val : ℂ) * Complex.I)).re = Real.cos (ang r.val) :=
    fun r => Complex.exp_ofReal_mul_I_re (ang r.val)
  simp_rw [hterm] at hre
  by_cases hd : n ∣ d
  · simp only [if_pos hd, Complex.natCast_re, ang] at hre ⊢
    exact hre
  · simp only [if_neg hd, Complex.zero_re, ang] at hre ⊢
    exact hre

private lemma cos_scaled_natAbs (n r : ℕ) (a : ℤ) (hn : n ≠ 0) :
    Real.cos (2 * Real.pi * (r : ℝ) * (a : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (r : ℝ) * (a.natAbs : ℝ) / (n : ℝ)) := by
  obtain ha | ha := Int.natAbs_eq a
  · conv_lhs =>
      rw [ha]
      rw [Int.cast_natCast]
  · rw [ha]
    have : ((-(a.natAbs : ℤ) : ℤ) : ℝ) = -((a.natAbs : ℕ) : ℝ) := by
      simp [Int.cast_neg, Int.cast_natCast]
    rw [this]
    simpa [neg_mul, mul_neg, neg_div] using
      (Real.cos_neg (2 * Real.pi * (r : ℝ) * ((a.natAbs : ℕ) : ℝ) / (n : ℝ))).symm

private lemma cos_mul_decompose (n r d : ℕ) (hn : n ≠ 0) :
    Real.cos (2 * Real.pi * (r : ℝ) / (n : ℝ)) *
        Real.cos (2 * Real.pi * (r : ℝ) * (d : ℝ) / (n : ℝ)) =
      (Real.cos (2 * Real.pi * (r : ℝ) * ((((d : ℤ) - 1).natAbs : ℕ) : ℝ) / (n : ℝ)) +
        Real.cos (2 * Real.pi * (r : ℝ) * ((d + 1 : ℕ) : ℝ) / (n : ℝ))) / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  set x : ℝ := 2 * Real.pi * (r : ℝ) / (n : ℝ)
  set y : ℝ := 2 * Real.pi * (r : ℝ) * (d : ℝ) / (n : ℝ)
  have h2 : 2 * Real.cos x * Real.cos y = Real.cos (x - y) + Real.cos (x + y) :=
    Real.two_mul_cos_mul_cos x y
  have hdiv : Real.cos x * Real.cos y = (Real.cos (x - y) + Real.cos (x + y)) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
    simpa [mul_assoc, mul_left_comm, mul_comm] using h2
  have hsub : x - y = 2 * Real.pi * (r : ℝ) * ((((1 : ℤ) - d) : ℤ) : ℝ) / (n : ℝ) := by
    simp only [x, y]
    field_simp [hn0]
    push_cast
    ring
  have hadd : x + y = 2 * Real.pi * (r : ℝ) * ((d + 1 : ℕ) : ℝ) / (n : ℝ) := by
    simp only [x, y]
    field_simp [hn0]
    push_cast
    ring
  rw [hdiv, hsub, hadd]
  have hleft :
      Real.cos (2 * Real.pi * (r : ℝ) * ((((1 : ℤ) - d) : ℤ) : ℝ) / (n : ℝ)) =
        Real.cos (2 * Real.pi * (r : ℝ) * ((((d : ℤ) - 1).natAbs : ℕ) : ℝ) / (n : ℝ)) := by
    have habs : ((1 : ℤ) - d).natAbs = ((d : ℤ) - 1).natAbs := by
      rw [show ((1 : ℤ) - d) = -((d : ℤ) - 1) by ring]
      exact Int.natAbs_neg _
    simpa [habs] using cos_scaled_natAbs n r ((1 : ℤ) - d) hn
  rw [hleft]

private lemma sum_half_add {n : ℕ} (A B : Fin n → ℝ) :
    ∑ r : Fin n, (A r + B r) / 2 = ((∑ r, A r) + ∑ r, B r) / 2 := by
  have hsplit : ∀ r : Fin n, (A r + B r) / 2 = A r / 2 + B r / 2 := fun r => by ring
  simp_rw [hsplit, sum_add_distrib, div_eq_mul_inv, ← sum_mul]
  ring

private lemma sum_cos_prod {k : ℕ} (hk : 1 ≤ k) (d : ℕ) (hd : d < len k) :
    ∑ r : Fin (len k),
        Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) *
          Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ)) =
      if d = 1 ∨ d = len k - 1 then (len k : ℝ) / 2 else 0 := by
  have hn := len_ne_zero hk
  have hterm : ∀ r : Fin (len k),
      Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) *
          Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ)) =
        (Real.cos (2 * Real.pi * (r.val : ℝ) * ((((d : ℤ) - 1).natAbs : ℕ) : ℝ) / (len k : ℝ)) +
          Real.cos (2 * Real.pi * (r.val : ℝ) * ((d + 1 : ℕ) : ℝ) / (len k : ℝ))) / 2 :=
    fun r => cos_mul_decompose (len k) r.val d hn
  simp_rw [hterm, sum_half_add]
  have hA := sum_cos_nat (len k) (((d : ℤ) - 1).natAbs) hn
  have hB := sum_cos_nat (len k) (d + 1) hn
  rw [hA, hB]
  have hBiff : len k ∣ d + 1 ↔ d = len k - 1 := by
    constructor
    · intro h
      have hle : len k ≤ d + 1 := Nat.le_of_dvd (by omega) h
      omega
    · intro h
      have : d + 1 = len k := by omega
      simp [this]
  have hAiff : len k ∣ ((d : ℤ) - 1).natAbs ↔ d = 1 := by
    constructor
    · intro h
      by_cases h1 : d = 1
      · exact h1
      · by_cases h0 : d = 0
        · have heq : ((d : ℤ) - 1) = -1 := by
            have hd0 : (d : ℤ) = 0 := by exact_mod_cast h0
            rw [hd0]
            decide
          rw [heq] at h
          have hone : (-1 : ℤ).natAbs = 1 := by decide
          rw [hone] at h
          have : len k = 1 := Nat.dvd_one.mp h
          have := len_ge_three hk
          omega
        · have hge : 1 ≤ d := by omega
          have habs : ((d : ℤ) - 1).natAbs = d - 1 :=
            Int.natAbs_natCast_sub_natCast_of_ge (a := d) (b := 1) hge
          rw [habs] at h
          exact absurd h (not_dvd_of_pos_lt (by omega) (by omega))
    · intro h
      have : ((1 : ℤ) - 1).natAbs = 0 := by decide
      simpa [h, this] using dvd_zero (len k)
  by_cases h1 : d = 1
  · have hAv : len k ∣ ((d : ℤ) - 1).natAbs := hAiff.mpr h1
    have hBv : ¬ len k ∣ d + 1 := by
      intro h
      have := len_ge_three hk
      omega
    rw [if_pos hAv, if_neg hBv, if_pos (Or.inl h1)]
    ring
  · by_cases h2 : d = len k - 1
    · have hBv : len k ∣ d + 1 := hBiff.mpr h2
      have hAv : ¬ len k ∣ ((d : ℤ) - 1).natAbs := fun h => h1 (hAiff.mp h)
      rw [if_neg hAv, if_pos hBv, if_pos (Or.inr h2)]
      ring
    · have hAv : ¬ len k ∣ ((d : ℤ) - 1).natAbs := fun h => h1 (hAiff.mp h)
      have hBv : ¬ len k ∣ d + 1 := fun h => h2 (hBiff.mp h)
      have hnot : ¬ (d = 1 ∨ d = len k - 1) := by
        intro h
        rcases h with h | h
        · exact h1 h
        · exact h2 h
      rw [if_neg hAv, if_neg hBv, if_neg hnot]
      ring

private lemma cos_complement {k : ℕ} (hk : 1 ≤ k) (r : ℕ) (hr : r ≤ len k) :
    Real.cos (2 * Real.pi * ((len k - r : ℕ) : ℝ) / (len k : ℝ)) =
      Real.cos (2 * Real.pi * (r : ℝ) / (len k : ℝ)) := by
  rw [Nat.cast_sub hr]
  have hn0 : (len k : ℝ) ≠ 0 := by exact_mod_cast len_ne_zero hk
  have heq : 2 * Real.pi * ((len k : ℝ) - r) / (len k : ℝ) =
      2 * Real.pi - 2 * Real.pi * (r : ℝ) / (len k : ℝ) := by
    field_simp [hn0]
  rw [heq, Real.cos_two_pi_sub]

private lemma cos_mode_lower {k : ℕ} (hk : 1 ≤ k) (r : Fin (len k)) (hr : r ≠ 0) :
    -ccos k ≤ Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) := by
  have hr0 : r.val ≠ 0 := by
    intro h
    exact hr (Fin.ext (by simpa using h))
  let m0 : ℕ := min r.val (len k - r.val)
  have hm_pos : 1 ≤ m0 := by
    have hrv : 1 ≤ r.val := by omega
    have hcv : 1 ≤ len k - r.val := by have := r.isLt; omega
    by_cases h : r.val ≤ len k - r.val
    · rw [show m0 = r.val from min_eq_left h]; exact hrv
    · rw [show m0 = len k - r.val from min_eq_right (le_of_not_ge h)]; exact hcv
  have hmk : m0 ≤ k := by
    by_cases h : r.val ≤ k
    · have hle : r.val ≤ len k - r.val := by
        have : len k = 2 * k + 1 := by simp [len]
        omega
      rw [show m0 = r.val from min_eq_left hle]
      exact h
    · have hc : len k - r.val ≤ k := by
        have : len k = 2 * k + 1 := by simp [len]
        omega
      exact le_trans (min_le_right _ _) hc
  have hcos : Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) =
      Real.cos (2 * Real.pi * (m0 : ℝ) / (len k : ℝ)) := by
    by_cases h : r.val ≤ len k - r.val
    · simp [show m0 = r.val from min_eq_left h]
    · rw [show m0 = len k - r.val from min_eq_right (le_of_not_ge h)]
      exact (cos_complement hk r.val r.isLt.le).symm
  rw [hcos]
  have hn0 : (0 : ℝ) < len k := len_pos_real hk
  have hnat : 2 * m0 + 1 ≤ len k := by
    have : len k = 2 * k + 1 := by simp [len]
    omega
  have hreal : (2 : ℝ) * (m0 : ℝ) + 1 ≤ (len k : ℝ) := by exact_mod_cast hnat
  have hang : 2 * Real.pi * (m0 : ℝ) / (len k : ℝ) ≤ Real.pi - Real.pi / (len k : ℝ) := by
    rw [div_le_iff₀ hn0]
    have htarget : (Real.pi - Real.pi / (len k : ℝ)) * (len k : ℝ) =
        Real.pi * ((len k : ℝ) - (1 : ℝ)) := by
      field_simp [hn0.ne']
    rw [htarget]
    nlinarith [hreal, Real.pi_pos]
  have hnonneg : 0 ≤ 2 * Real.pi * (m0 : ℝ) / (len k : ℝ) := by positivity
  have htop : Real.pi - Real.pi / (len k : ℝ) ≤ Real.pi := by
    have : 0 ≤ Real.pi / (len k : ℝ) := by positivity
    linarith
  have hdec := Real.cos_le_cos_of_nonneg_of_le_pi hnonneg htop hang
  simpa [ccos, Real.cos_pi_sub] using hdec

private lemma weight_nonneg {k : ℕ} (hk : 1 ≤ k) (r : Fin (len k)) : 0 ≤ weight k r := by
  have hθ : 0 ≤ theta k / (len k : ℝ) := le_of_lt (div_pos (theta_pos hk) (len_pos_real hk))
  by_cases hr : r = 0
  · haveI : NeZero (len k) := ⟨len_ne_zero hk⟩
    rw [hr, weight]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
    refine mul_nonneg hθ ?_
    have hdiv : (0 : ℝ) ≤ 1 / ccos k := div_nonneg zero_le_one (le_of_lt (ccos_pos hk))
    exact add_nonneg zero_le_one hdiv
  · have hcos := cos_mode_lower hk r hr
    have hc := ccos_pos hk
    have hfac : 0 ≤ 1 + Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) / ccos k := by
      have : -1 ≤ Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) / ccos k := by
        rw [le_div_iff₀ hc]
        nlinarith
      linarith
    rw [weight]
    exact mul_nonneg hθ hfac

private lemma weight_zero {k : ℕ} (hk : 1 ≤ k) : weight k 0 = 1 := by
  haveI : NeZero (len k) := ⟨len_ne_zero hk⟩
  have hc : Real.cos (Real.pi / (len k : ℝ)) ≠ 0 := by
    have h := ccos_pos hk
    simpa [ccos] using h.ne'
  have hd : 1 + Real.cos (Real.pi / (len k : ℝ)) ≠ 0 := by
    have h := ccos_pos hk
    simp only [ccos] at h
    linarith
  have hn0 : (len k : ℝ) ≠ 0 := (len_pos_real hk).ne'
  unfold weight theta ccos lovaszThetaOddCycle
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
  field_simp [hc, hd, hn0]
  ring

private lemma weight_split {k : ℕ} (hk : 1 ≤ k) (r : Fin (len k)) :
    weight k r =
      theta k / (len k : ℝ) +
        theta k / ((len k : ℝ) * ccos k) *
          Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) := by
  have hc : ccos k ≠ 0 := (ccos_pos hk).ne'
  have hn0 : (len k : ℝ) ≠ 0 := (len_pos_real hk).ne'
  unfold weight
  field_simp [hc, hn0]

private lemma dvd_iff_zero {k : ℕ} (hk : 1 ≤ k) {d : ℕ} (hd : d < len k) :
    len k ∣ d ↔ d = 0 := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · rfl
    · exact absurd h (not_dvd_of_pos_lt hpos hd)
  · rintro rfl
    exact dvd_zero _

private lemma weighted_eval {k : ℕ} (hk : 1 ≤ k) (d : ℕ) (hd : d < len k) :
    ∑ r : Fin (len k), weight k r *
        Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ)) =
      if d = 0 then theta k
      else if d = 1 ∨ d = len k - 1 then theta k / (2 * ccos k) else 0 := by
  have hn := len_ne_zero hk
  have hc : ccos k ≠ 0 := (ccos_pos hk).ne'
  have hn0 : (len k : ℝ) ≠ 0 := (len_pos_real hk).ne'
  have hsplit : ∀ r : Fin (len k),
      weight k r * Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ)) =
        theta k / (len k : ℝ) * Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ)) +
          theta k / ((len k : ℝ) * ccos k) *
            (Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) *
              Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ))) := by
    intro r
    rw [weight_split hk r]
    set c1 : ℝ := Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ))
    set c2 : ℝ := Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ))
    ring
  simp_rw [hsplit, sum_add_distrib]
  have h1 : ∑ r : Fin (len k), theta k / (len k : ℝ) *
        Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ)) =
      theta k / (len k : ℝ) * ∑ r : Fin (len k),
        Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ)) := by
    rw [← mul_sum]
  have h2 : ∑ r : Fin (len k), theta k / ((len k : ℝ) * ccos k) *
        (Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) *
          Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ))) =
      theta k / ((len k : ℝ) * ccos k) * ∑ r : Fin (len k),
        Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) *
          Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ)) := by
    rw [← mul_sum]
  rw [h1, h2, sum_cos_nat (len k) d hn, sum_cos_prod hk d hd]
  have hdvd := dvd_iff_zero hk hd
  by_cases h0 : d = 0
  · have hd0 : len k ∣ d := hdvd.mpr h0
    have hnot : ¬ (d = 1 ∨ d = len k - 1) := by
      have := len_ge_three hk
      simp [h0]
      omega
    simp only [if_pos hd0, if_pos h0, if_neg hnot]
    field_simp [hn0]
    ring
  · have hnd : ¬ len k ∣ d := fun h => h0 (hdvd.mp h)
    by_cases hadj : d = 1 ∨ d = len k - 1
    · simp only [if_neg hnd, if_neg h0, if_pos hadj]
      field_simp [hn0, hc]
      ring
    · simp only [if_neg hnd, if_neg h0, if_neg hadj]
      ring

private lemma sub_val_of_le' {n : ℕ} {i j : Fin n} (h : j ≤ i) :
    (i - j).val = i.val - j.val :=
  Fin.sub_val_of_le h

private lemma sub_val_of_not_le {n : ℕ} {i j : Fin n} (h : ¬ j ≤ i) :
    (i - j).val = n + i.val - j.val := by
  exact Fin.coe_sub_iff_lt.mpr (lt_of_not_ge h)

private lemma cos_mode_diff {k : ℕ} (hk : 1 ≤ k) (r i j : Fin (len k)) :
    Real.cos (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ) -
        2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (len k : ℝ)) =
      Real.cos (2 * Real.pi * (r.val : ℝ) * ((i - j).val : ℝ) / (len k : ℝ)) := by
  have hn0 : (len k : ℝ) ≠ 0 := (len_pos_real hk).ne'
  by_cases hji : j ≤ i
  · have hcast : ((i - j).val : ℝ) = (i.val : ℝ) - (j.val : ℝ) := by
      rw [sub_val_of_le' hji, Nat.cast_sub ((Fin.le_def).mp hji)]
    rw [hcast]
    congr 1
    field_simp [hn0]
  · have hle : j.val ≤ len k + i.val := by
      have := j.isLt
      omega
    have hcast : ((i - j).val : ℝ) = (len k : ℝ) + (i.val : ℝ) - (j.val : ℝ) := by
      rw [sub_val_of_not_le hji, Nat.cast_sub hle, Nat.cast_add]
    have hang :
        2 * Real.pi * (r.val : ℝ) * ((i - j).val : ℝ) / (len k : ℝ) =
          (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ) -
            2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (len k : ℝ)) +
            r.val * (2 * Real.pi) := by
      rw [hcast, div_eq_iff hn0]
      field_simp [hn0]
      ring
    rw [hang]
    exact (Real.cos_add_nat_mul_two_pi _ r.val).symm

private lemma val_neg_one {k : ℕ} (hk : 1 ≤ k) : ((-1 : Fin (len k)) : ℕ) = len k - 1 := by
  haveI : NeZero (len k) := ⟨len_ne_zero hk⟩
  rw [Fin.val_neg', Fin.val_one']
  have h1 : 1 % len k = 1 := Nat.mod_eq_of_lt (by have := len_ge_three hk; omega)
  rw [h1]
  exact Nat.mod_eq_of_lt (by have := len_ge_three hk; omega)

private lemma sub_val_eq_zero {n : ℕ} [NeZero n] (i j : Fin n) : (i - j).val = 0 ↔ i = j := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply Fin.ext
    simpa using h
  · rintro rfl
    simp

private lemma cycleAdj_iff {k : ℕ} (hk : 1 ≤ k) (i j : Fin (len k)) :
    (cycleGraph (len k)).Adj i j ↔ (i - j).val = 1 ∨ (i - j).val = len k - 1 := by
  haveI : NeZero (len k) := ⟨len_ne_zero hk⟩
  have hone : ((1 : Fin (len k)) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by have := len_ge_three hk; omega)
  rw [cycleGraph_adj']
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      have heq : j - i = 1 := Fin.ext (by rw [h, hone])
      have hsub : i - j = -1 := by
        have hj : j = i + 1 := (sub_eq_iff_eq_add').mp heq
        rw [hj, sub_add_eq_sub_sub, sub_self, zero_sub]
      rw [hsub]
      exact val_neg_one hk
  · rintro (h | h)
    · exact Or.inl h
    · right
      have hsub : i - j = -1 := Fin.ext (by rw [h, val_neg_one hk])
      have hneg : j - i = 1 := by
        have := congrArg Neg.neg hsub
        simpa using this
      rw [hneg, hone]

private lemma entry_diag {k : ℕ} (i : Fin (len k)) : entry k i i = theta k := by
  simp [entry]

private lemma entry_of_diff {k : ℕ} (hk : 1 ≤ k) (i j : Fin (len k)) :
    entry k i j =
      if (i - j).val = 0 then theta k
      else if (i - j).val = 1 ∨ (i - j).val = len k - 1 then theta k / (2 * ccos k)
      else 0 := by
  haveI : NeZero (len k) := ⟨len_ne_zero hk⟩
  by_cases h0 : (i - j).val = 0
  · have hij : i = j := (sub_val_eq_zero i j).mp h0
    simp [entry, hij, h0]
  · have hne : i ≠ j := by
      intro h
      exact h0 ((sub_val_eq_zero i j).mpr h)
    by_cases hadj : (i - j).val = 1 ∨ (i - j).val = len k - 1
    · have ha : (cycleGraph (len k)).Adj i j := (cycleAdj_iff hk i j).mpr hadj
      rw [entry, if_neg hne, if_pos ha, if_neg h0, if_pos hadj]
    · have hna : ¬ (cycleGraph (len k)).Adj i j := by
        intro ha
        exact hadj ((cycleAdj_iff hk i j).mp ha)
      rw [entry, if_neg hne, if_neg hna, if_neg h0, if_neg hadj]

private lemma phi_cos {k : ℕ} (r : Fin (len k)) (i : Fin (len k)) :
    phi k (r, false) i =
      Real.sqrt (weight k r) *
        Real.cos (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ)) := by
  simp [phi]

private lemma phi_sin {k : ℕ} (r : Fin (len k)) (i : Fin (len k)) :
    phi k (r, true) i =
      Real.sqrt (weight k r) *
        Real.sin (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ)) := by
  simp [phi]

private lemma phi_one {k : ℕ} (hk : 1 ≤ k) (i : Fin (len k)) : phi k (0, false) i = 1 := by
  haveI : NeZero (len k) := ⟨len_ne_zero hk⟩
  rw [phi_cos, weight_zero hk, Real.sqrt_one]
  simp [Fin.val_zero, Real.cos_zero]

private lemma phi_pair {k : ℕ} (hk : 1 ≤ k) (r : Fin (len k)) (i j : Fin (len k)) :
    phi k (r, false) i * phi k (r, false) j + phi k (r, true) i * phi k (r, true) j =
      weight k r * Real.cos
        (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ) -
          2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (len k : ℝ)) := by
  rw [phi_cos, phi_cos, phi_sin, phi_sin]
  have hw := weight_nonneg hk r
  set s : ℝ := Real.sqrt (weight k r)
  set ci : ℝ := Real.cos (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ))
  set cj : ℝ := Real.cos (2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (len k : ℝ))
  set si : ℝ := Real.sin (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ))
  set sj : ℝ := Real.sin (2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (len k : ℝ))
  have hs : s * s = weight k r := Real.mul_self_sqrt hw
  have htrig : ci * cj + si * sj =
      Real.cos (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ) -
        2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (len k : ℝ)) := by
    simpa [ci, cj, si, sj] using
      (Real.cos_sub (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ))
        (2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (len k : ℝ))).symm
  calc
      (s * ci) * (s * cj) + (s * si) * (s * sj)
        = s * s * (ci * cj + si * sj) := by ring
    _ = weight k r * (ci * cj + si * sj) := by rw [hs]
    _ = weight k r * Real.cos
          (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ) -
            2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (len k : ℝ)) := by rw [htrig]

private lemma sum_fin_bool {n : ℕ} {β : Type*} [AddCommMonoid β] (f : Fin n × Bool → β) :
    ∑ t : Fin n × Bool, f t = ∑ r : Fin n, (f (r, false) + f (r, true)) := by
  classical
  rw [← univ_product_univ, sum_product]
  refine sum_congr rfl fun r _ => ?_
  have : (univ : Finset Bool) = {false, true} := by
    ext b
    cases b <;> simp
  rw [this, sum_pair (by decide : (false : Bool) ≠ true)]

private lemma entry_sos {k : ℕ} (hk : 1 ≤ k) (i j : Fin (len k)) :
    entry k i j = ∑ t : Fin (len k) × Bool, phi k t i * phi k t j := by
  rw [entry_of_diff hk i j, ← weighted_eval hk (i - j).val (i - j).isLt]
  have hcos : ∀ r : Fin (len k),
      Real.cos (2 * Real.pi * (r.val : ℝ) * ((i - j).val : ℝ) / (len k : ℝ)) =
        Real.cos (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ) -
          2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (len k : ℝ)) :=
    fun r => (cos_mode_diff hk r i j).symm
  simp_rw [hcos]
  rw [sum_fin_bool (fun t => phi k t i * phi k t j)]
  refine sum_congr rfl fun r _ => (phi_pair hk r i j).symm

private lemma prod_factor {k m : ℕ} (hk : 1 ≤ k) (x y : Fin m → Fin (len k)) :
    (∏ s, entry k (x s) (y s)) =
      ∑ g : Fin m → Fin (len k) × Bool,
        (∏ s, phi k (g s) (x s)) * (∏ s, phi k (g s) (y s)) := by
  classical
  simp_rw [entry_sos hk]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun g _ => prod_mul_distrib

private lemma prod_diag {k m : ℕ} (x : Fin m → Fin (len k)) :
    (∏ s : Fin m, entry k (x s) (x s)) = theta k ^ m := by
  simp_rw [entry_diag]
  rw [prod_const, card_univ, Fintype.card_fin]

private lemma prod_off {k m : ℕ} (hk : 1 ≤ k) {S : Finset (Fin m → Fin (len k))}
    (hS : (strongPow (cycleGraph (len k)) m).IsIndepSet (S : Set (Fin m → Fin (len k))))
    {x y : Fin m → Fin (len k)} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    (∏ s, entry k (x s) (y s)) = 0 := by
  classical
  have hna : ¬ (strongPow (cycleGraph (len k)) m).Adj x y :=
    hS (by simpa using hx) (by simpa using hy) hne
  have hex : ∃ i, x i ≠ y i ∧ ¬ (cycleGraph (len k)).Adj (x i) (y i) := by
    by_contra hall
    have hall' : ∀ i, x i = y i ∨ (cycleGraph (len k)).Adj (x i) (y i) := by
      intro i
      by_cases hxy : x i = y i
      · exact Or.inl hxy
      · by_cases ha : (cycleGraph (len k)).Adj (x i) (y i)
        · exact Or.inr ha
        · exact absurd ⟨i, hxy, ha⟩ hall
    exact hna ⟨hne, hall'⟩
  obtain ⟨i, hi, hna_i⟩ := hex
  refine prod_eq_zero (mem_univ i) ?_
  simp [entry, hi, hna_i]

end ShannonOddCycle

namespace SevenCycleFourier
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 ShannonOddCycle
open scoped BigOperators
noncomputable section
abbrev Mode := Fin 7 × Bool
abbrev Word (n : ℕ) := Fin n → Fin 7
abbrev origin : Mode := (0,false)
def feature (t : Mode) (a : Fin 7) := phi 3 t a
def theta := lovaszThetaOddCycle 7
theorem theta_pos : 0<theta := ShannonOddCycle.theta_pos (k:=3) (by decide)
theorem origin_feature (a : Fin 7) : feature origin a=1 := phi_one (k:=3) (by decide) a
theorem feature_abs (t : Mode) (a : Fin 7) : |feature t a| ≤ 1 := by
  have h : weight 3 t.1 ≤ 1 := by
    have hc := ccos_pos (k:=3) (by decide)
    have c1 := Real.cos_le_one (2*Real.pi*(t.1.val:ℝ)/(len 3:ℝ))
    unfold weight ShannonOddCycle.theta lovaszThetaOddCycle
    change (7*ccos 3/(1+ccos 3))/7*(1+Real.cos (2*Real.pi*(t.1.val:ℝ)/(len 3:ℝ))/ccos 3) ≤ 1
    field_simp
    nlinarith
  have sq := Real.sq_sqrt (weight_nonneg (k:=3) (by decide) t.1)
  have bound : Real.sqrt (weight 3 t.1) ≤ 1 := by nlinarith [Real.sqrt_nonneg (weight 3 t.1)]
  unfold feature phi
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_one₀ bound (abs_nonneg _)
  split
  · exact abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  · exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩


def firstScale : ℝ := Real.sqrt (weight 3 1)
theorem firstScale_pos : 0 < firstScale := by
  apply Real.sqrt_pos.mpr
  unfold weight
  have hc := ccos_pos (k:=3) (by decide)
  have ht := ShannonOddCycle.theta_pos (k:=3) (by decide)
  have arg : 0 < Real.cos (2*Real.pi*(1:Fin (len 3)).val/(len 3:ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    norm_num [len]
    constructor <;> linarith [Real.pi_pos]
  positivity
theorem first_cos (a : Fin 7) :
    feature (1,false) a = firstScale * Real.cos (2*Real.pi*a.val/7) := by
  simp [feature, firstScale, phi,len]
theorem first_sin (a : Fin 7) :
    feature (1,true) a = firstScale * Real.sin (2*Real.pi*a.val/7) := by
  simp [feature, firstScale, phi,len]

def row {n : ℕ} (x : Word n) (s : Fin n→Mode) := ∏ i,feature (s i) (x i)

theorem dot_row {n : ℕ} {C : Finset (Word n)}
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (C:Set _))
    {x y : Word n} (hx : x∈C) (hy : y∈C) :
    ∑ s : Fin n→Mode,row x s*row y s = if x=y then theta^n else 0 := by
  change (∑ s : Fin n→Mode, (∏ i,phi 3 (s i) (x i))*(∏ i,phi 3 (s i) (y i)))=_
  rw [←prod_factor (k:=3) (by decide)]
  split
  next h => subst y; exact prod_diag (k:=3) x
  next h => exact prod_off (k:=3) (by decide) ind hx hy h
end
end SevenCycleFourier


namespace SevenCycleDual
open Finset ComplexConjugate
open scoped BigOperators
noncomputable section

abbrev Letter := ZMod 7
abbrev Block (n : ℕ) := Fin n → Letter
abbrev ch : AddChar Letter ℂ := ZMod.stdAddChar
def c : ℝ := Real.cos (Real.pi / 7)
def w (r : Letter) : ℝ := (c + (ch r).re) / (1+c)

theorem c_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

theorem ch_neg (r : Letter) : ch (-r) = conj (ch r) := by
  change ((ZMod.toCircle (-r) : Circle) : ℂ) = _
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

theorem ch_re (r : Letter) : (ch r).re = Real.cos (2*Real.pi*r.val/7) := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  congr 1
  ring

theorem w_neg (r : Letter) : w (-r)=w r := by simp [w,ch_neg]
theorem w_zero : w 0=1 := by
  have h := c_pos
  simp [w,add_comm c,show 1+c≠0 by linarith]
theorem w_nonneg (r : Letter) : 0 ≤ w r := by
  have short (a : Letter) (ha : a.val ≤ 3) : 0 ≤ w a := by
    have bound : (a.val:ℝ) ≤ 3 := by exact_mod_cast ha
    have le := Real.cos_le_cos_of_nonneg_of_le_pi (x:=2*Real.pi*a.val/7)
      (y:=Real.pi-Real.pi/7) (by positivity) (by linarith [Real.pi_pos])
      (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr bound)])
    rw [Real.cos_pi_sub] at le
    unfold w
    rw [ch_re]
    apply div_nonneg _ (by linarith [c_pos])
    unfold c
    linarith
  have halves : ∀ a : Letter, a.val≤3 ∨ (-a).val≤3 := by decide +kernel
  rcases halves r with h|h
  · exact short r h
  · rw [←w_neg]; exact short (-r) h

theorem w_one : w 1=2*c-1 := by
  have hp := c_pos
  unfold w
  rw [ch_re]
  have one : (1:Letter).val=1 := by decide
  rw [one]
  push_cast
  rw [show 2*Real.pi*1/7=2*(Real.pi/7) by ring,Real.cos_two_mul]
  change (c + (2*c^2-1))/(1+c)=2*c-1
  field_simp
  ring

private theorem charSum (t : Letter) :
    ∑ r : Letter,ch (t*r)=if t=0 then (7:ℂ) else 0 := by
  split_ifs with h
  · simp [h,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 7 h)

def kernel (x : Letter) : ℂ := ∑ r : Letter,(w r:ℂ)*ch (r*x)

theorem kernel_eval (x : Letter) :
    (2*(1+c):ℂ) * kernel x =
    2*(c:ℂ)*(if x=0 then 7 else 0) + (if x+1=0 then 7 else 0) + (if x-1=0 then 7 else 0) := by
  unfold kernel
  rw [mul_sum]
  have term (r : Letter) :
      (2*(1+c):ℂ)*((w r:ℂ)*ch (r*x)) =
       2*(c:ℂ)*ch (x*r) + ch ((x+1)*r) + ch ((x-1)*r) := by
    have h : (1+(c:ℂ)) ≠ 0 := by exact_mod_cast show (1:ℝ)+c≠0 by linarith [c_pos]
    have hpair := Complex.add_conj (ch r)
    rw [← ch_neg] at hpair
    push_cast at hpair
    rw [add_mul,sub_mul,sub_eq_add_neg,one_mul,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,mul_comm r x]
    unfold w
    push_cast
    field_simp
    linear_combination -(ch (x*r))*hpair
  simp_rw [term]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,charSum,charSum,charSum]

theorem kernel_zero : kernel 0=(SevenCycleFourier.theta:ℂ) := by
  have h := kernel_eval 0
  simp [show (1:Letter)≠0 by decide, show (-1:Letter)≠0 by decide] at h
  change kernel 0 = ((7*c/(1+c):ℝ):ℂ)
  push_cast
  have nz : (1+(c:ℂ))≠0 := by exact_mod_cast show (1:ℝ)+c≠0 by linarith [c_pos]
  field_simp
  linear_combination h/2

theorem kernel_far (x : Letter) (a : x≠0) (b : x≠1) (d : x≠ -1) : kernel x=0 := by
  have h := kernel_eval x
  have p : x+1≠0 := by simpa only [ne_eq,add_eq_zero_iff_eq_neg] using d
  have m : x-1≠0 := sub_ne_zero.mpr b
  simp [a,p,m] at h
  exact h.resolve_left (by exact_mod_cast show 1+c≠0 by linarith [c_pos])

end
end SevenCycleDual



namespace SevenCycleDual
open Finset ComplexConjugate SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section

def mass {n : ℕ} (s : Block n) : ℝ := ∏ i,w (s i)
def tone {n : ℕ} (s x : Block n) : ℂ := ∏ i,ch (s i*x i)
def amplitude {n : ℕ} (C : Finset (Block n)) (s : Block n) : ℂ := ∑ x∈C,tone s x

theorem mass_nonneg {n : ℕ} (s : Block n) : 0 ≤ mass s :=
  prod_nonneg fun i _ => w_nonneg (s i)

private theorem difference {n : ℕ} (x y s : Block n) :
    ∏ i,ch (s i*(x i-y i)) = tone s x * conj (tone s y) := by
  unfold tone
  rw [map_prod,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,ch_neg]

theorem expand {n : ℕ} (x y : Block n) :
    ∏ i,kernel (x i-y i) = ∑ s : Block n,(mass s:ℂ)*(tone s x*conj (tone s y)) := by
  simp only [kernel,Fintype.prod_sum]
  apply sum_congr rfl
  intro s _
  rw [prod_mul_distrib,difference]
  simp [mass]

private theorem almost_delta {n : ℕ} {C : Finset (Block n)}
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (↑C : Set (Block n)))
    {x y : Block n} (hx : x∈C) (hy : y∈C) :
    ∏ i,kernel (x i-y i)=if x=y then (SevenCycleFourier.theta:ℂ)^n else 0 := by
  split_ifs with eq
  · subst y
    simp [kernel_zero]
  · have existsFar : ∃ i, x i-y i≠0 ∧ x i-y i≠1 ∧ x i-y i≠ -1 := by
      by_contra! hall
      apply ind hx hy eq
      refine ⟨eq,?_⟩
      have bridge : ∀ a b : Fin 7,(a-b=0 ∨ a-b=1 ∨ a-b= -1) →
          a=b ∨ (cycleGraph 7).Adj a b := by decide +kernel
      intro i
      apply bridge
      by_cases z : x i-y i=0
      · exact Or.inl z
      by_cases o : x i-y i=1
      · exact Or.inr (Or.inl o)
      exact Or.inr (Or.inr (hall i z o))
    obtain ⟨i,z,o,m⟩ := existsFar
    exact prod_eq_zero (mem_univ i) (kernel_far _ z o m)

/-- The complete Fourier energy identity for any zero-error seven-cycle code. -/
theorem energy {n : ℕ} (C : Finset (Block n))
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (↑C : Set (Block n))) :
    (C.card:ℝ)*SevenCycleFourier.theta^n =
      ∑ s : Block n,mass s * Complex.normSq (amplitude C s) := by
  classical
  have diagonal : (∑ x∈C,∑ y∈C,∏ i,kernel (x i-y i)) =
      (C.card:ℂ)*(SevenCycleFourier.theta:ℂ)^n := by
    calc
      _ = ∑ x∈C,∑ y∈C,if x=y then (SevenCycleFourier.theta:ℂ)^n else 0 := by
        apply sum_congr rfl; intro x hx
        apply sum_congr rfl; intro y hy
        exact almost_delta ind hx hy
      _ = _ := by simp
  have rearrange : (∑ x∈C,∑ y∈C,∏ i,kernel (x i-y i)) =
      ∑ s : Block n,(mass s:ℂ)*(amplitude C s*conj (amplitude C s)) := by
    simp_rw [expand]
    calc
      _ = ∑ x∈C,∑ s : Block n,∑ y∈C,(mass s:ℂ)*(tone s x*conj (tone s y)) := by
        apply sum_congr rfl; intro x _; exact sum_comm
      _ = ∑ s : Block n,∑ x∈C,∑ y∈C,(mass s:ℂ)*(tone s x*conj (tone s y)) := sum_comm
      _ = _ := by
        apply sum_congr rfl; intro s _
        simp only [amplitude,map_sum,sum_mul]
        simp only [mul_sum]
  have h := diagonal.symm.trans rearrange
  simp_rw [Complex.mul_conj] at h
  exact_mod_cast h

end
end SevenCycleDual



namespace SevenCycleParity
open Finset SevenCycleDual ComplexConjugate
open scoped BigOperators
noncomputable section

theorem tone_difference {m : ℕ} (s x y : Block m) :
    tone s (x-y)=tone s x*conj (tone s y) := by
  unfold tone
  rw [map_prod,←prod_mul_distrib]
  apply prod_congr rfl; intro i _
  rw [Pi.sub_apply,mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,ch_neg]

end
end SevenCycleParity


open Polynomial OMA.S_itp_shannon_capacity_c7

namespace SevenCycleQuantitative
noncomputable section

def cubic (R : Type*) [CommRing R] : R[X] :=
  X^3 + C 7 * X^2 - C 49 * X + C 49

theorem theta_cubic : (cubic ℝ).eval (lovaszThetaOddCycle 7) = 0 := by
  let x := Real.pi / 7
  let c := Real.cos x
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by dsimp [x]; linarith [Real.pi_pos],
    by dsimp [x]; linarith [Real.pi_pos]⟩
  have h : Real.cos (3*x) = -Real.cos (2*(2*x)) := by
    rw [show 3*x=Real.pi-2*(2*x) by dsimp [x]; ring, Real.cos_pi_sub]
  rw [Real.cos_three_mul,Real.cos_two_mul,Real.cos_two_mul] at h
  have product : (c+1)*(8*c^3-4*c^2-4*c+1)=0 := by
    dsimp [c]
    linear_combination h
  have root := (mul_eq_zero.mp product).resolve_left (by linarith)
  simp only [cubic,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C]
  change (7*c/(1+c))^3+7*(7*c/(1+c))^2-49*(7*c/(1+c))+49=0
  field_simp
  linear_combination 49*root

theorem cubic_degree (R : Type*) [CommRing R] [Nontrivial R] : (cubic R).natDegree=3 := by
  unfold cubic
  compute_degree!

theorem cubic_monic (R : Type*) [CommRing R] [Nontrivial R] : (cubic R).Monic := by
  unfold cubic
  monicity!

theorem cubic_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (cubic R).map f = cubic S := by simp [cubic, map_ofNat]

theorem cubic_irr_int : Irreducible (cubic ℤ) := by
  apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) (cubic ℤ) (cubic_monic ℤ)
  rw [cubic_map, (cubic_monic (ZMod 3)).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [cubic_degree]; decide) (by rw [cubic_degree])]
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro r hr
  have h := (mem_roots (cubic_monic (ZMod 3)).ne_zero).mp hr
  have nz : ∀ t : ZMod 3, t^3+7*t^2-49*t+49 ≠ 0 := by decide
  exact nz r (by simpa [Polynomial.IsRoot,cubic] using h)

theorem cubic_irr_rat : Irreducible (cubic ℚ) := by
  simpa [cubic_map] using
    ((cubic_monic ℤ).irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp cubic_irr_int

end
end SevenCycleQuantitative



namespace SevenCycleDual
open Finset SimpleGraph Polynomial OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section
open SevenCycleFourier (theta)

theorem theta_interval : 331/100 < theta ∧ theta < 83/25 := by
  have cubic := SevenCycleQuantitative.theta_cubic
  simp only [SevenCycleQuantitative.cubic,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at cubic
  change theta^3+7*theta^2-49*theta+49=0 at cubic
  have cosLower := Real.cos_le_cos_of_nonneg_of_le_pi
    (x:=Real.pi/7) (y:=Real.pi/6) (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six] at cosLower
  have low : 3 ≤ theta := by
    change 3 ≤ 7*c/(1+c)
    rw [le_div_iff₀ (by linarith [c_pos])]
    change Real.sqrt 3 / 2 ≤ c at cosLower
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3]
  constructor
  · by_contra! h
    have b : 0 ≤ theta^2+(331/100)*theta+(331/100)^2+7*(theta+331/100)-49 := by
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) low 2]
    nlinarith only [cubic,mul_nonneg (sub_nonneg.mpr h) b]
  · by_contra! h
    have b : 0 ≤ theta^2+(83/25)*theta+(83/25)^2+7*(theta+83/25)-49 := by
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) low 2]
    nlinarith only [cubic,mul_nonneg (sub_nonneg.mpr h) b]

theorem first_lower : 79/100 ≤ w 1 := by
  have h := theta_interval.1
  change 331/100 < 7*c/(1+c) at h
  rw [lt_div_iff₀ (by linarith [c_pos])] at h
  rw [w_one]; linarith

def dot {n : ℕ} (s x : Block n) : Letter := ∑ i,s i*x i

theorem tone_dot {n : ℕ} (s x : Block n) : tone s x=ch (dot s x) := by
  have eq (T : Finset (Fin n)) : ∏ i∈T,ch (s i*x i)=ch (∑ i∈T,s i*x i) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T h ih => rw [prod_insert h,sum_insert h,AddChar.map_add_eq_mul,ih]
  exact eq univ

theorem constant_amplitude {n : ℕ} (C : Finset (Block n)) (s : Block n) (b : Letter)
    (h : ∀ x∈C,dot s x=b) :
    Complex.normSq (amplitude C s)=(C.card:ℝ)^2 := by
  have equal : amplitude C s=(C.card:ℂ)*ch b := by
    unfold amplitude
    calc _ = ∑ _x∈C,ch b := sum_congr rfl fun x hx => by rw [tone_dot,h x hx]
         _ = _ := by simp
  rw [equal,map_mul,ZMod.stdAddChar_apply,Circle.normSq_coe,mul_one]
  simp [Complex.normSq_apply,pow_two]

theorem two_modes {n : ℕ} (C : Finset (Block n))
    (ind : (strongPow (cycleGraph 7) n).IsIndepSet (↑C : Set (Block n)))
    (s : Block n) (hs : s≠0) (b : Letter) (h : ∀ x∈C,dot s x=b) :
    (1+mass s)*(C.card:ℝ)^2 ≤ (C.card:ℝ)*theta^n := by
  classical
  have zeroBias := constant_amplitude C 0 0 (by simp [dot])
  have other := constant_amplitude C s b h
  let term (t : Block n) := mass t * Complex.normSq (amplitude C t)
  have pos (t : Block n) : 0 ≤ term t := mul_nonneg (mass_nonneg t) (Complex.normSq_nonneg _)
  have le : ∑ t∈({s,0}:Finset (Block n)),term t ≤ ∑ t : Block n,term t :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ => pos t)
  have mz : mass (0 : Block n)=1 := by simp [mass,w_zero]
  rw [←energy C ind] at le
  simp [term,hs,mz,zeroBias,other] at le
  linarith

/-- A length-13 code in one nontrivial ternary affine hyperplane has fewer
than 7^8 words. Its words need not be closed under addition. -/
theorem hyperplane_bound (C : Finset (Block 13))
    (ind : (strongPow (cycleGraph 7) 13).IsIndepSet (↑C : Set (Block 13)))
    (s : Block 13) (hs : s≠0) (ternary : ∀ i,s i=0 ∨ s i=1 ∨ s i= -1)
    (b : Letter) (h : ∀ x∈C,dot s x=b) : C.card < 7^8 := by
  have coord (i : Fin 13) : 79/100 ≤ w (s i) := by
    rcases ternary i with e|e|e <;> rw [e]
    · rw [w_zero]; norm_num
    · exact first_lower
    · rw [w_neg]; exact first_lower
  have lower : (79/100:ℝ)^13 ≤ mass s := by
    calc _ = ∏ _i : Fin 13,(79/100:ℝ) := by rw [prod_const,card_univ,Fintype.card_fin]
         _ ≤ _ := prod_le_prod (fun i _=>by norm_num) (fun i _=>coord i)
  have up := pow_lt_pow_left₀ theta_interval.2 SevenCycleFourier.theta_pos.le (by decide : (13:ℕ)≠0)
  have two := two_modes C ind s hs b h
  by_contra! hc
  have size : (7:ℝ)^8 ≤ (C.card:ℝ) := by exact_mod_cast hc
  have cpos : 0 < (C.card:ℝ) := by linarith
  have rate : (1+mass s)*(C.card:ℝ) ≤ theta^13 := by
    apply le_of_mul_le_mul_right _ cpos
    nlinarith only [two]
  have num : (83/25:ℝ)^13 < (1+(79/100:ℝ)^13)*7^8 := by norm_num
  have factor := mul_le_mul (show 1+(79/100:ℝ)^13 ≤ 1+mass s by linarith) size
    (by positivity) (by linarith [mass_nonneg s])
  linarith

end
end SevenCycleDual



namespace SevenCycleRobust
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators Topology
noncomputable section
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def separating {d : ℕ} (G : SimpleGraph V) (x y : Fin d→V) : Finset (Fin d) :=
  univ.filter fun i=>x i≠y i ∧ ¬G.Adj (x i) (y i)

def robust {d : ℕ} (G : SimpleGraph V) (r : ℕ) (C : Finset (Fin d→V)) : Prop :=
  ∀ x∈C,∀ y∈C,x ≠ y → r < (separating G x y).card


end
end SevenCycleRobust


namespace SevenCycleRobust
open Finset SevenCycleDual SevenCycleFourier SevenCycleParity SimpleGraph ComplexConjugate OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section
open Classical

private theorem sep_at {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : Fin n→V} {i : Fin n} (h : i∈separating G x y) : x i≠y i ∧ ¬G.Adj (x i) (y i) :=
  (mem_filter.mp h).2

theorem sum_weight : (∑ a : Letter,w a)=theta := by
  have h:=kernel_zero
  simp [kernel] at h
  exact_mod_cast h

/-- Replace the Lovász weights in any erased set of coordinates. The entire
product-weighted Fourier second moment still factors exactly. -/
theorem spectral_marginal {n r : ℕ} (C : Finset (Block n)) (safe : robust (cycleGraph 7) r C)
    (T : Finset (Fin n)) (small : T.card≤r) (f : Fin n→Letter→ℝ)
    (base : ∀ i,i∉T → f i=w) :
    (∑ s : Block n,(∏ i,f i (s i))*Complex.normSq (amplitude C s)) =
      (C.card:ℝ)*∏ i,∑ a : Letter,f i a := by
  let k (i : Fin n) (z : Letter) := ∑ a : Letter,(f i a:ℂ)*ch (a*z)
  have expand' (x y : Block n) : (∏ i,k i (x i-y i)) =
      ∑ s : Block n,((∏ i,f i (s i):ℝ):ℂ)*(tone s x*conj (tone s y)) := by
    simp only [k,Fintype.prod_sum]
    apply sum_congr rfl; intro s _
    rw [prod_mul_distrib,←tone_difference]
    simp [tone,Pi.sub_apply]
  have far : ∀ a b : Fin 7,a≠b → ¬(cycleGraph 7).Adj a b → a-b≠0 ∧ a-b≠1 ∧ a-b≠ -1 := by decide +kernel
  have diagonal (x y : Block n) (hx : x∈C) (hy : y∈C) :
      (∏ i,k i (x i-y i)) = if x=y then ((∏ i,∑ a : Letter,f i a : ℝ):ℂ) else 0 := by
    by_cases eq : x=y
    · subst y; simp [k]
    · rw [if_neg eq]
      obtain ⟨i,inside,out⟩ : ∃ i,i∈separating (cycleGraph 7) x y ∧ i∉T := by
        by_contra! subset; exact (not_le.mpr (safe x hx y hy eq)) ((card_le_card subset).trans small)
      obtain ⟨ne,noedge⟩ := sep_at (V:=Fin 7) inside
      obtain ⟨zero,plus,minus⟩ := far _ _ ne noedge
      apply prod_eq_zero (mem_univ i)
      change (∑ a,(f i a:ℂ)*ch (a*(x i-y i)))=0
      rw [base i out]; exact kernel_far _ zero plus minus
  have all : (∑ x∈C,∑ y∈C,∏ i,k i (x i-y i))=(C.card:ℂ)*((∏ i,∑ a:Letter,f i a:ℝ):ℂ) := by
    calc _ = ∑ x∈C,∑ y∈C,if x=y then ((∏ i,∑ a : Letter,f i a : ℝ):ℂ) else 0 :=
           sum_congr rfl (fun x hx=>sum_congr rfl (fun y hy=>diagonal x y hx hy))
         _ = _ := by simp
  have regroup : (∑ x∈C,∑ y∈C,∏ i,k i (x i-y i)) =
      ∑ s : Block n,((∏ i,f i (s i):ℝ):ℂ)*(amplitude C s*conj (amplitude C s)) := by
    simp_rw [expand']
    calc _ = ∑ x∈C,∑ s : Block n,∑ y∈C,((∏ i,f i (s i):ℝ):ℂ)*(tone s x*conj (tone s y)) :=
           sum_congr rfl (fun x _=>sum_comm)
         _ = ∑ s : Block n,∑ x∈C,∑ y∈C,((∏ i,f i (s i):ℝ):ℂ)*(tone s x*conj (tone s y)) := sum_comm
         _ = _ := by
           apply sum_congr rfl; intro s _; simp only [amplitude,map_sum,sum_mul,mul_sum]; exact sum_comm
  have val := regroup.symm.trans all
  simp_rw [Complex.mul_conj] at val
  exact_mod_cast val

end
end SevenCycleRobust



namespace SevenCycleRobust
open Finset SevenCycleDual SevenCycleFourier SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section
open Classical

def zeroFeature (a : Letter) : ℝ := (if a=0 then theta else 0)-1
def erasureFeature (S : Finset (Fin n)) (s : Block n) : ℝ := ∏ i∈S,zeroFeature (s i)
def spectralPower (C : Finset (Block n)) (s : Block n) := mass s*Complex.normSq (amplitude C s)

theorem feature_mean : (∑ a : Letter,w a*zeroFeature a)=0 := by
  simp [zeroFeature,mul_sub,mul_ite,sum_sub_distrib,w_zero,sum_weight]

theorem feature_variance : (∑ a : Letter,w a*(zeroFeature a)^2)=theta*(theta-1) := by
  have e (a : Letter) : w a*(zeroFeature a)^2 =
      (theta-2)*(w a*zeroFeature a)+(theta-1)*w a := by
    by_cases z : a=0 <;> simp [zeroFeature,z] <;> ring
  simp_rw [e]; rw [sum_add_distrib,←mul_sum,←mul_sum,feature_mean,sum_weight]; ring

theorem erasure_orthogonal {n r : ℕ} (C : Finset (Block n)) (safe : robust (cycleGraph 7) r C)
    (S T : Finset (Fin n)) (small : (S∪T).card≤r) :
    (∑ s : Block n,spectralPower C s*(erasureFeature S s*erasureFeature T s)) =
      if S=T then (C.card:ℝ)*theta^n*(theta-1)^S.card else 0 := by
  let factor (S : Finset (Fin n)) (i : Fin n) (a : Letter) := if i∈S then zeroFeature a else 1
  let f (i : Fin n) (a : Letter) := w a*(factor S i a*factor T i a)
  have same (Q : Finset (Fin n)) (s : Block n) : (∏ i,factor Q i (s i))=erasureFeature Q s := by
    simp [factor,erasureFeature,prod_ite,filter_mem_eq_inter]
  have val (s : Block n) : spectralPower C s*(erasureFeature S s*erasureFeature T s)=
      (∏ i,f i (s i))*Complex.normSq (amplitude C s) := by
    simp only [spectralPower,f,prod_mul_distrib,same,mass]; ring
  simp_rw [val]
  rw [spectral_marginal C safe (S∪T) small f (by
    intro i hi; funext a
    obtain ⟨s,t⟩ := not_or.mp (fun h=>hi (mem_union.mpr h)); simp [f,factor,s,t])]
  by_cases eq : S=T
  · subst T; rw [if_pos rfl]
    have one (i : Fin n) : (∑ a : Letter,f i a)=theta*(if i∈S then theta-1 else 1) := by
      by_cases h : i∈S
      · simpa [f,factor,h,pow_two] using feature_variance
      · simp [f,factor,h,sum_weight]
    simp_rw [one]; rw [prod_mul_distrib]
    have onSet : (∏ i : Fin n,if i∈S then theta-1 else 1)=(theta-1)^S.card := by
      simp [prod_ite,filter_mem_eq_inter]
    rw [onSet]; simp [mul_assoc]
  · rw [if_neg eq]
    obtain ⟨i,diff⟩ : ∃ i,¬(i∈S ↔ i∈T) := by
      by_contra! every; exact eq (ext every)
    have zero : (∑ a : Letter,f i a)=0 := by
      by_cases s : i∈S <;> by_cases t : i∈T <;> simp_all [f,factor,feature_mean]
    rw [prod_eq_zero (mem_univ i) zero,mul_zero]

end
end SevenCycleRobust



namespace SevenCycleRobust
open Finset SevenCycleDual SevenCycleFourier SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section
open Classical

theorem weighted_support_bound {n r : ℕ} (C : Finset (Block n)) (safe : robust (cycleGraph 7) r C)
    (B : Finset (Finset (Fin n))) (empty : ∅∈B) (fits : ∀ S∈B,∀ T∈B,(S∪T).card≤r) :
    (C.card:ℝ)*(∑ S∈B,(theta-1)^S.card) ≤ theta^n := by
  let D := ∑ S∈B,(theta-1)^S.card
  let F (s : Block n) := ∑ S∈B,erasureFeature S s
  have positive : 0<theta-1 := by linarith [theta_interval.1]
  have dp : 0<D := by
    have h:=single_le_sum (f:=fun S : Finset (Fin n)=>(theta-1)^S.card)
      (fun S _=>pow_nonneg positive.le S.card) empty
    simpa [D] using (lt_of_lt_of_le (by simp : (0:ℝ)<(theta-1)^(∅:Finset (Fin n)).card) h)
  have atZero : F 0=D := by simp [F,D,erasureFeature,zeroFeature]
  have powerZero : spectralPower C 0=(C.card:ℝ)^2 := by
    simp [spectralPower,mass,w_zero,constant_amplitude C 0 0 (by simp [dot])]
  have nonneg (s : Block n) : 0 ≤ spectralPower C s :=
    mul_nonneg (mass_nonneg s) (Complex.normSq_nonneg _)
  have value : (∑ s : Block n,spectralPower C s*(F s)^2)=(C.card:ℝ)*theta^n*D := by
    calc _ = ∑ s : Block n,∑ S∈B,∑ T∈B,spectralPower C s*(erasureFeature S s*erasureFeature T s) := by
           simp only [F,pow_two,sum_mul,mul_sum]
           apply sum_congr rfl; intro s _; apply sum_congr rfl; intro S _
           apply sum_congr rfl; intro T _; ring
         _ = ∑ S∈B,∑ T∈B,∑ s : Block n,spectralPower C s*(erasureFeature S s*erasureFeature T s) := by
           rw [sum_comm]; exact sum_congr rfl (fun _ _=>sum_comm)
         _ = ∑ S∈B,∑ T∈B,if S=T then (C.card:ℝ)*theta^n*(theta-1)^S.card else 0 := by
           apply sum_congr rfl; intro S hS; apply sum_congr rfl; intro T hT
           exact erasure_orthogonal C safe S T (fits S hS T hT)
         _ = _ := by simp [D,mul_sum]
  have hpeak := single_le_sum (f:=fun s : Block n=>spectralPower C s*(F s)^2)
    (fun s _=>mul_nonneg (nonneg s) (sq_nonneg _)) (mem_univ (0:Block n))
  rw [atZero,powerZero,value] at hpeak
  by_cases emptyC : C.card=0
  · simp [emptyC,theta_pos.le]
  · have cpos : (0:ℝ)<C.card := by exact_mod_cast Nat.pos_of_ne_zero emptyC
    have product : ((C.card:ℝ)*D)*((C.card:ℝ)*D) ≤ ((C.card:ℝ)*D)*theta^n := by nlinarith only [hpeak]
    exact le_of_mul_le_mul_left product (mul_pos cpos dp)

/-- Exact binomial upper bound for a seven-cycle code surviving 2t erasures.
The weight per chosen coordinate is theta(C₇)−1. -/
theorem weighted_erasure_bound {n t : ℕ} (C : Finset (Block n)) (safe : robust (cycleGraph 7) (2*t) C) :
    (C.card:ℝ)*(∑ j∈range (t+1),(n.choose j:ℝ)*(theta-1)^j) ≤ theta^n := by
  let B := (univ : Finset (Finset (Fin n))).filter fun S=>S.card≤t
  have bound:= weighted_support_bound C safe B (by simp [B]) (by
    intro S hs T ht
    have a := (mem_filter.mp hs).2; have b := (mem_filter.mp ht).2
    exact (card_union_le S T).trans (by omega))
  have maps (S) (hs : S∈B) : S.card∈range (t+1) := mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hs).2)
  have eq : (∑ S∈B,(theta-1)^S.card)=∑ j∈range (t+1),(n.choose j:ℝ)*(theta-1)^j := by
    rw [←sum_fiberwise_of_maps_to maps]
    apply sum_congr rfl; intro j hj
    have fiber : B.filter (fun S=>S.card=j)=(univ:Finset (Fin n)).powersetCard j := by
      ext S; have small : j≤t := Nat.le_of_lt_succ (mem_range.mp hj)
      simp [B,mem_powersetCard]; omega
    calc _ = ∑ _S∈B.filter (fun S=>S.card=j),(theta-1)^j := by
           apply sum_congr rfl; intro S hs; rw [(mem_filter.mp hs).2]
         _ = _ := by simp [fiber]
  rwa [←eq]

end
end SevenCycleRobust



namespace SevenCycleRobust
open Finset Polynomial SevenCycleDual SevenCycleFourier SimpleGraph OMA.S_itp_shannon_capacity_c7
noncomputable section

theorem theta_decimal_window : 331766/100000 < theta ∧ theta < 331767/100000 := by
  have cubic := SevenCycleQuantitative.theta_cubic
  simp only [SevenCycleQuantitative.cubic,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at cubic
  change theta^3+7*theta^2-49*theta+49=0 at cubic
  have t : 3≤theta := by linarith [theta_interval.1]
  have coeff (q : ℝ) (lo : 3≤q) : 0≤theta^2+theta*q+q^2+7*(theta+q)-49 := by
    nlinarith only [sq_nonneg (theta-3),sq_nonneg (q-3),mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr lo),lo,t]
  constructor
  · by_contra! bad
    have k:=coeff (331766/100000) (by norm_num)
    nlinarith only [mul_nonneg (sub_nonneg.mpr bad) k,cubic]
  · by_contra! bad
    have k:=coeff (331767/100000) (by norm_num)
    nlinarith only [mul_nonneg (sub_nonneg.mpr bad) k,cubic]

theorem seven_with_two_erasures {C : Finset (Block 7)} (safe : robust (cycleGraph 7) 2 C) : C.card≤256 := by
  have bound := weighted_erasure_bound (t:=1) C safe
  have sum : (∑ j∈range (1+1),(Nat.choose 7 j:ℝ)*(theta-1)^j)=1+7*(theta-1) := by
    simp [sum_range_succ]
  rw [sum] at bound
  by_contra! more
  have many : (257:ℝ)≤C.card := by exact_mod_cast more
  have denom : 0≤1+7*(theta-1) := by linarith [theta_interval.1]
  have cap := pow_le_pow_left₀ theta_pos.le theta_decimal_window.2.le 7
  have bad : (331767/100000:ℝ)^7<257*(1+7*(331766/100000-1)) := by norm_num
  nlinarith only [bound,cap,bad,theta_decimal_window.1,mul_nonneg (sub_nonneg.mpr many) denom]

end
end SevenCycleRobust



namespace SevenCycleRobust
open Finset SevenCycleFourier SevenCycleDual SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section

private theorem block_choose (m h k : ℕ) : (m.choose h)^k ≤ (m*k).choose (h*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ,Nat.add_choose_eq]
    apply (Nat.mul_le_mul_right _ ih).trans
    exact single_le_sum (f:=fun ij : ℕ×ℕ=>(m*k).choose ij.1*m.choose ij.2)
      (fun _ _=>Nat.zero_le _) (show (h*k,h)∈antidiagonal (h*k+h) by simp)

private theorem decimal_block :
    (331767/100000:ℝ)^2000 < (3257/1000:ℝ)^2000*(Nat.choose 2000 5:ℝ)*(231766/100000:ℝ)^5 := by
  have exactInt : (331767:ℕ)^2000 * 1000^2000 * 100000^5 <
      3257^2000 * (2000:ℕ).choose 5 * 231766^5 * 100000^2000 := by decide +kernel
  have h : (331767:ℝ)^2000 * 1000^2000 * 100000^5 <
      3257^2000 * (Nat.choose 2000 5:ℝ) * 231766^5 * 100000^2000 := by exact_mod_cast exactInt
  have divide (a b c d u v w : ℝ) (hu : 0<u) (hv : 0<v) (hw : 0<w)
      (h : a*v*w<b*c*d*u) : a/u<b/v*c*(d/w) := by
    have eq : b/v*c*(d/w)=(b*c*d)/(v*w) := by field_simp
    rw [eq,div_lt_div_iff₀ hu (mul_pos hv hw)]; nlinarith only [h]
  simp only [div_pow]
  exact divide _ _ _ _ _ _ _ (by positivity) (by positivity) (by positivity) h

private theorem block_rate {n k : ℕ} (positive : 0<k) (fits : 2000*k≤n) (C : Finset (Block n))
    (safe : robust (cycleGraph 7) (10*k) C) : (C.card:ℝ)<theta^(n-2000*k)*(3257/1000:ℝ)^(2000*k) := by
  let z:=theta-1
  have zp : 0<z := by dsimp [z]; linarith [theta_interval.1]
  let V : ℝ := (Nat.choose 2000 5:ℝ)*z^5
  have vp : 0<V := mul_pos (by exact_mod_cast Nat.choose_pos (by decide : 5≤2000)) (pow_pos zp _)
  have bound := weighted_erasure_bound (t:=5*k) C (by convert safe using 1 <;> ring_nf)
  have choose : ((Nat.choose 2000 5:ℕ):ℝ)^k ≤ (Nat.choose n (5*k):ℝ) := by
    exact_mod_cast (block_choose 2000 5 k).trans (Nat.choose_le_choose (5*k) fits)
  have vol : V^k ≤ ∑ j∈range (5*k+1),(Nat.choose n j:ℝ)*z^j := by
    rw [show V=(Nat.choose 2000 5:ℝ)*z^5 from rfl,mul_pow,←pow_mul]
    apply (mul_le_mul_of_nonneg_right choose (pow_nonneg zp.le _)).trans
    exact single_le_sum (f:=fun j=>(Nat.choose n j:ℝ)*z^j)
      (fun j _=>mul_nonneg (by positivity) (pow_nonneg zp.le _)) (by simp)
  have zlo : 231766/100000≤z := by dsimp [z]; linarith [theta_decimal_window.1]
  have numerical : theta^2000 < (3257/1000:ℝ)^2000*V := by
    apply (pow_le_pow_left₀ theta_pos.le theta_decimal_window.2.le _).trans_lt
    apply decimal_block.trans_le; dsimp [V]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) zlo _) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) 2000)
  have last := pow_lt_pow_left₀ numerical (pow_nonneg theta_pos.le _) positive.ne'
  rw [mul_pow,←pow_mul,←pow_mul] at last
  have cap : (C.card:ℝ)*V^k ≤ theta^n :=
    (mul_le_mul_of_nonneg_left vol (by positivity : (0:ℝ)≤C.card)).trans bound
  have split : theta^n=theta^(n-2000*k)*theta^(2000*k) := by rw [←pow_add,Nat.sub_add_cancel fits]
  rw [split] at cap
  have result := cap.trans_lt (mul_lt_mul_of_pos_left last (pow_pos theta_pos _))
  rw [←mul_assoc] at result; exact lt_of_mul_lt_mul_right result (pow_nonneg vp.le _)

/-- At any multiple of 2000 coordinates, tolerance of one erased input in
every 200 puts the code rate below 3.257. -/
theorem half_percent_ceiling (k : ℕ) (positive : 0<k) (C : Finset (Block (2000*k)))
    (safe : robust (cycleGraph 7) (10*k) C) : (C.card:ℝ)<(3257/1000:ℝ)^(2000*k) := by
  simpa using block_rate positive le_rfl C safe

/-- The leftover block has fewer than 2000 coordinates, so the prefactor is
bounded independently of n. -/
theorem half_percent_all {n : ℕ} (large : 2000≤n) (C : Finset (Block n))
    (safe : robust (cycleGraph 7) (n/200) C) :
    (C.card:ℝ)<theta^(n%2000)*(3257/1000:ℝ)^(2000*(n/2000)) := by
  have fits := Nat.mul_div_le n 2000
  have few : 10*(n/2000)≤n/200 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have good : robust (cycleGraph 7) (10*(n/2000)) C := fun x hx y hy ne=>few.trans_lt (safe x hx y hy ne)
  have out := block_rate (Nat.div_pos large (by decide)) (show 2000*(n/2000)≤n by omega) C good
  have split := Nat.mod_add_div n 2000
  rwa [show n-2000*(n/2000)=n%2000 by omega] at out

theorem half_percent_asymptotic {a : ℝ} (above : 3257/1000<a) :
    ∃ N : ℕ,∀ n : ℕ,N≤n → ∀ C : Finset (Block n),robust (cycleGraph 7) (n/200) C → (C.card:ℝ)<a^n := by
  let b : ℝ := 3257/1000
  have bp : 0<b := by norm_num [b]
  have ratio : 1<a/b := (lt_div_iff₀ bp).mpr (by simpa [b] using above)
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (theta^2000) ratio
  refine ⟨max 2000 K,?_⟩
  intro n hn C safe
  have lo := (le_max_left 2000 K).trans hn
  have exp := (le_max_right 2000 K).trans hn
  have tpow : theta^(n%2000)≤theta^2000 := pow_le_pow_right₀ (by linarith [theta_interval.1]) (Nat.mod_lt n (by decide)).le
  have bpow : b^(2000*(n/2000))≤b^n := pow_le_pow_right₀ (by norm_num [b]) (Nat.mul_div_le n 2000)
  calc (C.card:ℝ)<theta^(n%2000)*b^(2000*(n/2000)) := half_percent_all lo C safe
       _ ≤ theta^2000*b^n := mul_le_mul tpow bpow (pow_nonneg bp.le _) (pow_nonneg theta_pos.le _)
       _ < (a/b)^n*b^n := mul_lt_mul_of_pos_right (hK.trans_le (pow_le_pow_right₀ ratio.le exp)) (pow_pos bp _)
       _ = a^n := by rw [←mul_pow,div_mul_cancel₀ a bp.ne']

end
end SevenCycleRobust

namespace SevenCycleSubmission
open Finset SimpleGraph SevenCycleFourier SevenCycleDual OMA.S_itp_shannon_capacity_c7 SevenCycleRobust

theorem separation_reserve : 3*(3257/1000:ℝ)^2000 ≤ (32588/10000:ℝ)^2000 := by
  have i : 3*(32570:ℕ)^2000 ≤ 32588^2000 := by decide +kernel
  have h : 3*(32570:ℝ)^2000 ≤ 32588^2000 := by exact_mod_cast i
  rw [show (3257/1000:ℝ)=32570/10000 by norm_num, div_pow,div_pow,←mul_div_assoc]
  exact (div_le_div_iff_of_pos_right (by positivity)).mpr h

theorem reserve {n : ℕ} (divides : 2000∣n) (large : 2000≤n) (B : Finset (Fin n → Fin 7))
    (sep : robust (cycleGraph 7) (n/200) B) :
    (3:ℝ)^(n/2000)*B.card≤(32588/10000:ℝ)^n := by
  obtain ⟨k,rfl⟩:=divides
  have hk : 0<k := by omega
  have div200 : 2000*k/200=10*k := by omega
  have div2000 : 2000*k/2000=k := by omega
  rw [div200] at sep
  rw [div2000]
  have upper:=half_percent_ceiling k hk B sep
  have ratio:=pow_le_pow_left₀ (by positivity : (0:ℝ)≤3*(3257/1000:ℝ)^2000) separation_reserve k
  rw [mul_pow,←pow_mul,←pow_mul] at ratio
  exact (mul_le_mul_of_nonneg_left upper.le (by positivity)).trans ratio
end SevenCycleSubmission

theorem OMA.solution : OMA.R_itp_shannon_capacity_c7_R2_H1_R1.H1 := by
  refine ⟨32588/10000,by norm_num,?_,?_⟩
  · have h:=SevenCycleDual.theta_interval.1
    change (32588/10000:ℝ)<SevenCycleFourier.theta
    linarith
  · intro n divides large B sep
    apply SevenCycleSubmission.reserve divides large B
    intro x hx y hy ne
    have eq : SevenCycleRobust.separating (SimpleGraph.cycleGraph 7) x y =
        (Finset.univ.filter (fun i => x i≠y i ∧ ¬(SimpleGraph.cycleGraph 7).Adj (x i) (y i))) := by
      ext i; simp [SevenCycleRobust.separating]
    rw [eq]; exact sep x hx y hy ne
