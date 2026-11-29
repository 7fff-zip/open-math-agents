import OMAStatements.S_mo_135496
import Mathlib

namespace Gemini3Mo135496

open Filter Topology

noncomputable def H (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, 1 / ((i : ℝ) + 1)

noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | (n : ℝ) < H k}

noncomputable def z (x : ℂ) (A B : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc A B, 1 / (m : ℂ) ^ x

lemma H_zero : H 0 = 0 := by
  simp [H]

lemma H_succ (k : ℕ) : H (k + 1) = H k + 1 / ((k : ℝ) + 1) := by
  simp [H, Finset.sum_range_succ]

lemma H_strictMono : StrictMono H := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [H_succ]
  linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]

lemma H_le_self (k : ℕ) : H k ≤ k := by
  have h : H k ≤ ∑ _i ∈ Finset.range k, (1 : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [div_le_one (by positivity)]
    linarith
  simpa using h

lemma Ico_succ_right_eq_Icc (A B : ℕ) : Finset.Ico A (B + 1) = Finset.Icc A B := by
  ext m
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

lemma H_sub_H {A B : ℕ} (hAB : A ≤ B) :
    H B - H A = ∑ i ∈ Finset.Ico A B, 1 / ((i : ℝ) + 1) := by
  have h := Finset.sum_range_add_sum_Ico (fun i => 1 / ((i : ℝ) + 1)) hAB
  change H A + ∑ i ∈ Finset.Ico A B, 1 / ((i : ℝ) + 1) = H B at h
  linarith

lemma H_sub_H_pred {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    H B - H (A - 1) = ∑ m ∈ Finset.Icc A B, 1 / (m : ℝ) := by
  rw [H_sub_H (le_trans (Nat.sub_le A 1) hAB)]
  have h1 : A - 1 + 1 = A := Nat.sub_add_cancel hA
  have h2 : Finset.Icc A B = Finset.Ico (A - 1 + 1) (B + 1) := by
    rw [h1, Ico_succ_right_eq_Icc]
  rw [h2, ← Finset.sum_Ico_add (fun m : ℕ => 1 / (m : ℝ)) (A - 1) B 1]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

lemma log_succ_sub_log_le (m : ℕ) :
    Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne'] at h
  have hr : ((m : ℝ) + 2) / ((m : ℝ) + 1) - 1 = 1 / ((m : ℝ) + 1) := by
    field_simp
    ring
  linarith

lemma le_log_succ_sub_log {m : ℕ} (hm : 1 ≤ m) :
    1 / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hm0 hm1)
  rw [Real.log_div hm0.ne' hm1.ne'] at h
  have hr : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by
    field_simp
    ring
  linarith

lemma log_le_H (k : ℕ) : Real.log ((k : ℝ) + 1) ≤ H k := by
  have hsum :
      ∑ i ∈ Finset.range k, (Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1)) ≤ H k :=
    Finset.sum_le_sum fun i _ => log_succ_sub_log_le i
  have htel :
      ∑ i ∈ Finset.range k, (Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1)) =
        Real.log ((k : ℝ) + 1) := by
    have h := Finset.sum_range_sub (fun i : ℕ => Real.log ((i : ℝ) + 1)) k
    simp only [Nat.cast_zero, zero_add, Real.log_one, sub_zero] at h
    convert h using 2 with i
    push_cast
    ring_nf
  linarith

lemma set_nonempty (n : ℕ) : {k : ℕ | (n : ℝ) < H k}.Nonempty := by
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp (n : ℝ))
  refine ⟨k, ?_⟩
  have hk1 : Real.exp (n : ℝ) < (k : ℝ) + 1 := by linarith
  have hlog : (n : ℝ) < Real.log ((k : ℝ) + 1) :=
    (Real.lt_log_iff_exp_lt (by positivity)).2 hk1
  exact lt_of_lt_of_le hlog (log_le_H k)

lemma n_lt_H_a (n : ℕ) : (n : ℝ) < H (a n) :=
  Nat.sInf_mem (set_nonempty n)

lemma one_le_a (n : ℕ) : 1 ≤ a n := by
  by_contra h
  have ha0 : a n = 0 := by omega
  have hlt := n_lt_H_a n
  rw [ha0, H_zero] at hlt
  linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]

lemma H_a_pred_le (n : ℕ) : H (a n - 1) ≤ (n : ℝ) := by
  by_contra h
  push Not at h
  have hle : a n ≤ a n - 1 := Nat.sInf_le h
  have ha : 1 ≤ a n := one_le_a n
  omega

lemma H_a_eq (n : ℕ) : H (a n) = H (a n - 1) + 1 / (a n : ℝ) := by
  have ha : 1 ≤ a n := one_le_a n
  conv_lhs => rw [← Nat.sub_add_cancel ha, H_succ]
  have hcast : ((a n - 1 : ℕ) : ℝ) + 1 = (a n : ℝ) := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel ha]
  rw [hcast]

lemma H_a_le (n : ℕ) : H (a n) ≤ (n : ℝ) + 1 / (a n : ℝ) := by
  rw [H_a_eq]
  linarith [H_a_pred_le n]

lemma n_sub_inv_a_lt_H_a_pred (n : ℕ) : (n : ℝ) - 1 / (a n : ℝ) < H (a n - 1) := by
  linarith [n_lt_H_a n, H_a_eq n]

lemma succ_le_a (n : ℕ) : n + 1 ≤ a n := by
  have h : (n : ℝ) < (a n : ℝ) := lt_of_lt_of_le (n_lt_H_a n) (H_le_self (a n))
  exact_mod_cast h

lemma tendsto_a_atTop : Tendsto (fun n => (a n : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun n => by exact_mod_cast (le_trans (Nat.le_succ n) (succ_le_a n)))
    tendsto_natCast_atTop_atTop

lemma a_lt_a_succ (n : ℕ) : a n < a (n + 1) := by
  refine H_strictMono.lt_iff_lt.1 ?_
  have h1 : H (a n) ≤ (n : ℝ) + 1 / (a n : ℝ) := H_a_le n
  have ha : (1 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast one_le_a n
  have h2 : 1 / (a n : ℝ) ≤ 1 := div_le_one_of_le₀ ha (by positivity)
  have h3 : ((n + 1 : ℕ) : ℝ) < H (a (n + 1)) := n_lt_H_a (n + 1)
  push_cast at h3
  linarith

lemma H_sub_bounds {A B : ℕ} (h1 : 1 ≤ A) (hAB : A ≤ B) :
    Real.log ((B : ℝ) + 1) - Real.log ((A : ℝ) + 1) ≤ H B - H A ∧
      H B - H A ≤ Real.log (B : ℝ) - Real.log (A : ℝ) := by
  rw [H_sub_H hAB]
  have hsum_tel (g : ℕ → ℝ) :
      ∑ m ∈ Finset.Ico A B, (g (m + 1) - g m) = g B - g A := by
    have hA := Finset.sum_range_sub g A
    have hB := Finset.sum_range_sub g B
    have hsplit := Finset.sum_range_add_sum_Ico (fun m => g (m + 1) - g m) hAB
    linarith
  constructor
  · have hle : ∑ m ∈ Finset.Ico A B, (Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1)) ≤
        ∑ m ∈ Finset.Ico A B, 1 / ((m : ℝ) + 1) :=
      Finset.sum_le_sum fun m _ => log_succ_sub_log_le m
    have htel := hsum_tel (fun m : ℕ => Real.log ((m : ℝ) + 1))
    have hcongr : ∑ m ∈ Finset.Ico A B, (Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1)) =
        ∑ m ∈ Finset.Ico A B, (Real.log (((m + 1 : ℕ) : ℝ) + 1) - Real.log ((m : ℝ) + 1)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast
      ring_nf
    linarith
  · have hle : ∑ m ∈ Finset.Ico A B, 1 / ((m : ℝ) + 1) ≤
        ∑ m ∈ Finset.Ico A B, (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      exact le_log_succ_sub_log (le_trans h1 (Finset.mem_Ico.1 hm).1)
    have htel := hsum_tel (fun m : ℕ => Real.log (m : ℝ))
    have hcongr : ∑ m ∈ Finset.Ico A B, (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) =
        ∑ m ∈ Finset.Ico A B, (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast
      rfl
    linarith

lemma tendsto_inv_a : Tendsto (fun n => 1 / (a n : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_a_atTop

lemma tendsto_H_succ_sub_H : Tendsto (fun n => H (a (n + 1)) - H (a n)) atTop (nhds 1) := by
  have hlow : Tendsto (fun n => (1 : ℝ) - 1 / (a n : ℝ)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_a
    rwa [sub_zero] at h
  have hhigh : Tendsto (fun n => (1 : ℝ) + 1 / (a (n + 1) : ℝ)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_a.comp (tendsto_add_atTop_nat 1))
    rwa [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh (fun n => ?_) (fun n => ?_)
  · have h1 := n_lt_H_a (n + 1)
    have h2 := H_a_le n
    push_cast at h1
    linarith
  · have h1 := H_a_le (n + 1)
    have h2 := n_lt_H_a n
    push_cast at h1
    linarith

lemma tendsto_log_a_ratio :
    Tendsto (fun n => Real.log ((a (n + 1) : ℝ) / (a n : ℝ))) atTop (nhds 1) := by
  let corr : ℕ → ℝ := fun n =>
    Real.log ((1 + 1 / (a (n + 1) : ℝ)) / (1 + 1 / (a n : ℝ)))
  have hcorr_arg :
      Tendsto (fun n => (1 + 1 / (a (n + 1) : ℝ)) / (1 + 1 / (a n : ℝ))) atTop (nhds 1) := by
    have hnum : Tendsto (fun n => (1 : ℝ) + 1 / (a (n + 1) : ℝ)) atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_a.comp (tendsto_add_atTop_nat 1))
      rwa [add_zero] at h
    have hden : Tendsto (fun n => (1 : ℝ) + 1 / (a n : ℝ)) atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_a
      rwa [add_zero] at h
    have hdiv := hnum.div hden one_ne_zero
    rwa [div_one] at hdiv
  have hcorr : Tendsto corr atTop (nhds 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hcorr_arg
    rwa [Real.log_one] at h
  have hhigh : Tendsto (fun n => H (a (n + 1)) - H (a n) - corr n) atTop (nhds 1) := by
    have h := tendsto_H_succ_sub_H.sub hcorr
    rwa [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_H_succ_sub_H hhigh
    (fun n => ?_) (fun n => ?_)
  · have ha0 : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast one_le_a n
    have ha1 : (0 : ℝ) < (a (n + 1) : ℝ) := by exact_mod_cast one_le_a (n + 1)
    have hb := (H_sub_bounds (one_le_a n) (le_of_lt (a_lt_a_succ n))).2
    rw [Real.log_div ha1.ne' ha0.ne']
    exact hb
  · have ha0 : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast one_le_a n
    have ha1 : (0 : ℝ) < (a (n + 1) : ℝ) := by exact_mod_cast one_le_a (n + 1)
    have hb := (H_sub_bounds (one_le_a n) (le_of_lt (a_lt_a_succ n))).1
    have hp1 : (0 : ℝ) < (a n : ℝ) + 1 := by positivity
    have hp2 : (0 : ℝ) < (a (n + 1) : ℝ) + 1 := by positivity
    have hq1 : (0 : ℝ) < 1 + 1 / (a n : ℝ) := by positivity
    have hq2 : (0 : ℝ) < 1 + 1 / (a (n + 1) : ℝ) := by positivity
    have hlog_eq : Real.log ((a (n + 1) : ℝ) / (a n : ℝ)) =
        Real.log (((a (n + 1) : ℝ) + 1) / ((a n : ℝ) + 1)) - corr n := by
      dsimp only [corr]
      rw [← Real.log_div (div_pos hp2 hp1).ne' (div_pos hq2 hq1).ne']
      congr 1
      field_simp
    rw [hlog_eq, Real.log_div hp2.ne' hp1.ne']
    linarith

lemma tendsto_a_ratio :
    Tendsto (fun n => (a (n + 1) : ℝ) / (a n : ℝ)) atTop (nhds (Real.exp 1)) := by
  have hexp := (Real.continuous_exp.tendsto 1).comp tendsto_log_a_ratio
  refine hexp.congr fun n => ?_
  have ha0 : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast one_le_a n
  have ha1 : (0 : ℝ) < (a (n + 1) : ℝ) := by exact_mod_cast one_le_a (n + 1)
  exact Real.exp_log (div_pos ha1 ha0)

lemma tendsto_case_one :
    Tendsto (fun n => z 1 (a n) (a (n + 1)) / z 1 (a (n + 1)) (a (n + 2))) atTop
      (nhds (Complex.exp ((1 : ℂ) - 1))) := by
  have hz_eq (n : ℕ) : z 1 (a n) (a (n + 1)) = ((H (a (n + 1)) - H (a n - 1) : ℝ) : ℂ) := by
    rw [H_sub_H_pred (one_le_a n) (le_of_lt (a_lt_a_succ n))]
    simp [z, Complex.ofReal_sum]
  have hH_tend : Tendsto (fun n => H (a (n + 1)) - H (a n - 1)) atTop (nhds 1) := by
    have hlow : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    have hhigh : Tendsto (fun n => (1 : ℝ) + 1 / (a (n + 1) : ℝ) + 1 / (a n : ℝ)) atTop (nhds 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_a.comp (tendsto_add_atTop_nat 1))
      have h2 := h1.add tendsto_inv_a
      rwa [add_zero, add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh (fun n => ?_) (fun n => ?_)
    · have h1 := n_lt_H_a (n + 1)
      have h2 := H_a_pred_le n
      push_cast at h1
      linarith
    · have h1 := H_a_le (n + 1)
      have h2 := n_sub_inv_a_lt_H_a_pred n
      push_cast at h1
      linarith
  have hz_tend : Tendsto (fun n => z 1 (a n) (a (n + 1))) atTop (nhds (1 : ℂ)) := by
    have hc : Tendsto (fun n => ((H (a (n + 1)) - H (a n - 1) : ℝ) : ℂ)) atTop (nhds (1 : ℂ)) := by
      have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hH_tend
      rwa [Complex.ofReal_one] at h
    exact hc.congr fun n => (hz_eq n).symm
  have hz_tend2 : Tendsto (fun n => z 1 (a (n + 1)) (a (n + 2))) atTop (nhds (1 : ℂ)) :=
    hz_tend.comp (tendsto_add_atTop_nat 1)
  have hdiv := hz_tend.div hz_tend2 one_ne_zero
  rw [div_one] at hdiv
  rw [sub_self, Complex.exp_zero]
  exact hdiv

noncomputable def f (x : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-x * (Real.log t : ℂ))

noncomputable def F (x : ℂ) (t : ℝ) : ℂ :=
  Complex.exp ((1 - x) * (Real.log t : ℂ)) / (1 - x)

lemma one_div_nat_cpow (x : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    1 / (m : ℂ) ^ x = f x (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  rw [Complex.cpow_def_of_ne_zero hmc, one_div, ← Complex.exp_neg]
  congr 1
  have hlog : Complex.log (m : ℂ) = (Real.log (m : ℝ) : ℂ) :=
    (Complex.ofReal_log hm0.le).symm
  rw [hlog]
  ring

lemma hasDerivAt_log_ofReal {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => (Real.log s : ℂ)) (1 / (t : ℂ)) t := by
  have h := (Real.hasDerivAt_log ht.ne').ofReal_comp
  simpa [one_div] using h

lemma hasDerivAt_f (x : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (f x) (-x / (t : ℂ) * f x t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -x * (Real.log s : ℂ)) (-x * (1 / (t : ℂ))) t :=
    (hasDerivAt_log_ofReal ht).const_mul (-x)
  have h2 := Complex.hasDerivAt_exp _ |>.comp t h1
  refine h2.congr_deriv ?_
  change Complex.exp (-x * (Real.log t : ℂ)) * (-x * (1 / (t : ℂ))) = -x / (t : ℂ) * f x t
  simp only [f]
  ring

lemma hasDerivAt_F {x : ℂ} (hx1 : x ≠ 1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (F x) (f x t) t := by
  have h1 : HasDerivAt (fun s : ℝ => (1 - x) * (Real.log s : ℂ)) ((1 - x) * (1 / (t : ℂ))) t :=
    (hasDerivAt_log_ofReal ht).const_mul (1 - x)
  have h2 := (Complex.hasDerivAt_exp _ |>.comp t h1).div_const (1 - x)
  refine h2.congr_deriv ?_
  have hne : 1 - x ≠ 0 := sub_ne_zero.2 hx1.symm
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hexp : Complex.exp ((1 - x) * (Real.log t : ℂ)) = (t : ℂ) * f x t := by
    have hsplit : (1 - x) * (Real.log t : ℂ) = (Real.log t : ℂ) + (-x * (Real.log t : ℂ)) := by ring
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ht]
    rfl
  rw [hexp]
  field_simp [hne, htc]

lemma norm_f_eq (x : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖f x t‖ = t ^ (-x.re) := by
  rw [f, Complex.norm_exp, Real.rpow_def_of_pos ht]
  congr 1
  simp [Complex.mul_re]
  ring

lemma norm_deriv_f_eq (x : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖-x / (t : ℂ) * f x t‖ = ‖x‖ * t ^ (-x.re - 1) := by
  rw [norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le, norm_f_eq x ht]
  have hr : t ^ (-x.re - 1) = t⁻¹ * t ^ (-x.re) := by
    have h := Real.rpow_add ht (-1) (-x.re)
    rw [Real.rpow_neg_one] at h
    convert h using 2
    ring
  rw [hr]
  ring

lemma rpow_le_of_mem_Icc {A u p : ℝ} (hA : 0 < A) (h1 : A ≤ u) (h2 : u ≤ 3 * A) :
    u ^ p ≤ max 1 ((3 : ℝ) ^ p) * A ^ p := by
  have hdiv1 : 1 ≤ u / A := (one_le_div hA).2 h1
  have hdiv2 : u / A ≤ 3 := (div_le_iff₀ hA).2 h2
  have hu : u = A * (u / A) := by field_simp [hA.ne']
  conv_lhs => rw [hu, Real.mul_rpow hA.le (by linarith)]
  have hbound : (u / A) ^ p ≤ max 1 ((3 : ℝ) ^ p) := by
    rcases le_or_gt 0 p with hp | hp
    · exact le_trans (Real.rpow_le_rpow (by linarith) hdiv2 hp) (le_max_right _ _)
    · have h := Real.rpow_le_rpow_of_nonpos zero_lt_one hdiv1 hp.le
      rw [Real.one_rpow] at h
      exact le_trans h (le_max_left _ _)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hA.le p)

lemma step_error_bound (x : ℂ) (hx1 : x ≠ 1) {A B m : ℕ}
    (hA : 1 ≤ A) (hB : (B : ℝ) ≤ 3 * (A : ℝ)) (hm1 : A ≤ m) (hm2 : m < B) :
    ‖F x ((m : ℝ) + 1) - F x (m : ℝ) - f x (m : ℝ)‖ ≤
      (‖x‖ * max 1 ((3 : ℝ) ^ (-x.re - 1))) * (A : ℝ) ^ (-x.re - 1) := by
  set C : ℝ := (‖x‖ * max 1 ((3 : ℝ) ^ (-x.re - 1))) * (A : ℝ) ^ (-x.re - 1)
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hC_nonneg : 0 ≤ C := by positivity
  have hmA : (A : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmB : (m : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hm2
  have h_deriv_f_bound : ∀ t ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), ‖-x / (t : ℂ) * f x t‖ ≤ C := by
    intro t ht
    have htA : (A : ℝ) ≤ t := le_trans hmA ht.1
    have htB : t ≤ 3 * (A : ℝ) := le_trans ht.2 (le_trans hmB hB)
    have htpos : 0 < t := lt_of_lt_of_le hApos htA
    rw [norm_deriv_f_eq x htpos]
    have hr := rpow_le_of_mem_Icc hApos htA htB (p := -x.re - 1)
    calc ‖x‖ * t ^ (-x.re - 1)
        ≤ ‖x‖ * (max 1 ((3 : ℝ) ^ (-x.re - 1)) * (A : ℝ) ^ (-x.re - 1)) :=
          mul_le_mul_of_nonneg_left hr (norm_nonneg x)
      _ = C := by ring
  have h_f_diff : ∀ t ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), ‖f x t - f x (m : ℝ)‖ ≤ C := by
    intro t ht
    have hsub : Set.Icc (m : ℝ) t ⊆ Set.Icc (m : ℝ) ((m : ℝ) + 1) :=
      Set.Icc_subset_Icc_right ht.2
    have hbound : ‖f x t - f x (m : ℝ)‖ ≤ C * ‖t - (m : ℝ)‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f x) (f' := fun s => -x / (s : ℂ) * f x s)
        (fun s hs => (hasDerivAt_f x (lt_of_lt_of_le hApos (le_trans hmA (hsub hs).1))).hasDerivWithinAt)
        (fun s hs => h_deriv_f_bound s (hsub hs))
        (convex_Icc (m : ℝ) t)
        (Set.left_mem_Icc.2 ht.1) (Set.right_mem_Icc.2 ht.1)
    have hnorm : ‖t - (m : ℝ)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (sub_nonneg.2 ht.1)]
      linarith [ht.2]
    exact le_trans hbound (mul_le_of_le_one_right hC_nonneg hnorm)
  let g : ℝ → ℂ := fun t => F x t - ((t - (m : ℝ) : ℝ) : ℂ) * f x (m : ℝ)
  have hg_deriv : ∀ t ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1),
      HasDerivWithinAt g (f x t - f x (m : ℝ)) (Set.Icc (m : ℝ) ((m : ℝ) + 1)) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hApos (le_trans hmA ht.1)
    have hF := hasDerivAt_F hx1 htpos
    have hlin : HasDerivAt (fun s : ℝ => ((s - (m : ℝ) : ℝ) : ℂ) * f x (m : ℝ)) (f x (m : ℝ)) t := by
      have hsub : HasDerivAt (fun s : ℝ => ((s - (m : ℝ) : ℝ) : ℂ)) (1 : ℂ) t := by
        simpa using ((hasDerivAt_id t).sub_const (m : ℝ)).ofReal_comp
      simpa using hsub.mul_const (f x (m : ℝ))
    exact (hF.sub hlin).hasDerivWithinAt
  have hgb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv h_f_diff (convex_Icc (m : ℝ) ((m : ℝ) + 1))
    (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
  have hval : g ((m : ℝ) + 1) - g (m : ℝ) = F x ((m : ℝ) + 1) - F x (m : ℝ) - f x (m : ℝ) := by
    simp only [g]
    have h1 : (m : ℝ) + 1 - (m : ℝ) = 1 := by ring
    have h0 : (m : ℝ) - (m : ℝ) = 0 := by ring
    rw [h1, h0]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, sub_zero]
    ring
  have hdist : ‖((m : ℝ) + 1) - (m : ℝ)‖ = 1 := by
    have h1 : (m : ℝ) + 1 - (m : ℝ) = 1 := by ring
    rw [h1, norm_one]
  rw [hval, hdist, mul_one] at hgb
  exact hgb

lemma sum_error_bound (x : ℂ) (hx1 : x ≠ 1) {A B : ℕ}
    (hA : 1 ≤ A) (hAB : A ≤ B) (hB : (B : ℝ) ≤ 3 * (A : ℝ)) :
    ‖z x A B - (F x (B : ℝ) - F x (A : ℝ))‖ ≤
      (2 * (‖x‖ * max 1 ((3 : ℝ) ^ (-x.re - 1))) + max 1 ((3 : ℝ) ^ (-x.re))) *
        (A : ℝ) ^ (-x.re) := by
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hBpos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le hApos (by exact_mod_cast hAB)
  have hAB_real : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hz_split : z x A B = (∑ m ∈ Finset.Ico A B, f x (m : ℝ)) + f x (B : ℝ) := by
    rw [z, ← Ico_succ_right_eq_Icc, Finset.sum_Ico_succ_top hAB]
    congr 1
    · refine Finset.sum_congr rfl fun m hm => ?_
      exact one_div_nat_cpow x (le_trans hA (Finset.mem_Ico.1 hm).1)
    · exact one_div_nat_cpow x (le_trans hA hAB)
  have hF_tel : F x (B : ℝ) - F x (A : ℝ) =
      ∑ m ∈ Finset.Ico A B, (F x ((m : ℝ) + 1) - F x (m : ℝ)) := by
    have hsum : ∀ k : ℕ, ∑ m ∈ Finset.range k, (F x ((m + 1 : ℕ) : ℝ) - F x (m : ℝ)) =
        F x (k : ℝ) - F x (0 : ℝ) := by
      intro k
      simpa [Nat.cast_zero] using Finset.sum_range_sub (fun m : ℕ => F x (m : ℝ)) k
    have hsplit := Finset.sum_range_add_sum_Ico (fun m : ℕ => F x ((m + 1 : ℕ) : ℝ) - F x (m : ℝ)) hAB
    rw [hsum A, hsum B] at hsplit
    have hcongr : ∑ m ∈ Finset.Ico A B, (F x ((m + 1 : ℕ) : ℝ) - F x (m : ℝ)) =
        ∑ m ∈ Finset.Ico A B, (F x ((m : ℝ) + 1) - F x (m : ℝ)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast
      rfl
    rw [← hcongr]
    linear_combination -hsplit
  rw [hz_split, hF_tel]
  have hdiff : ((∑ m ∈ Finset.Ico A B, f x (m : ℝ)) + f x (B : ℝ)) -
      ∑ m ∈ Finset.Ico A B, (F x ((m : ℝ) + 1) - F x (m : ℝ)) =
      (∑ m ∈ Finset.Ico A B, (f x (m : ℝ) - (F x ((m : ℝ) + 1) - F x (m : ℝ)))) + f x (B : ℝ) := by
    have hsum : ∀ m ∈ Finset.Ico A B,
        f x (m : ℝ) - (F x ((m : ℝ) + 1) - F x (m : ℝ)) =
          f x (m : ℝ) - F x ((m : ℝ) + 1) + F x (m : ℝ) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hsum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  rw [hdiff]
  set c0 : ℝ := ‖x‖ * max 1 ((3 : ℝ) ^ (-x.re - 1))
  have hstep : ∑ m ∈ Finset.Ico A B, ‖f x (m : ℝ) - (F x ((m : ℝ) + 1) - F x (m : ℝ))‖ ≤
      ((B - A : ℕ) : ℝ) * (c0 * (A : ℝ) ^ (-x.re - 1)) := by
    have hle : ∑ m ∈ Finset.Ico A B, ‖f x (m : ℝ) - (F x ((m : ℝ) + 1) - F x (m : ℝ))‖ ≤
        ∑ _m ∈ Finset.Ico A B, (c0 * (A : ℝ) ^ (-x.re - 1)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hnorm : ‖f x (m : ℝ) - (F x ((m : ℝ) + 1) - F x (m : ℝ))‖ =
          ‖F x ((m : ℝ) + 1) - F x (m : ℝ) - f x (m : ℝ)‖ := by
        rw [← norm_neg]
        congr 1
        ring
      rw [hnorm]
      exact step_error_bound x hx1 hA hB (Finset.mem_Ico.1 hm).1 (Finset.mem_Ico.1 hm).2
    simpa [Nat.card_Ico, Finset.sum_const, nsmul_eq_mul] using hle
  have hcard : ((B - A : ℕ) : ℝ) ≤ 2 * (A : ℝ) := by
    rw [Nat.cast_sub hAB]
    linarith
  have hstep2 : ((B - A : ℕ) : ℝ) * (c0 * (A : ℝ) ^ (-x.re - 1)) ≤
      (2 * c0) * (A : ℝ) ^ (-x.re) := by
    have hrpow : (A : ℝ) * (A : ℝ) ^ (-x.re - 1) = (A : ℝ) ^ (-x.re) := by
      conv_lhs => lhs; rw [← Real.rpow_one (A : ℝ)]
      rw [← Real.rpow_add hApos]
      congr 1
      ring
    have hc0_nonneg : 0 ≤ c0 * (A : ℝ) ^ (-x.re - 1) := by positivity
    calc ((B - A : ℕ) : ℝ) * (c0 * (A : ℝ) ^ (-x.re - 1))
        ≤ (2 * (A : ℝ)) * (c0 * (A : ℝ) ^ (-x.re - 1)) :=
          mul_le_mul_of_nonneg_right hcard hc0_nonneg
      _ = (2 * c0) * ((A : ℝ) * (A : ℝ) ^ (-x.re - 1)) := by ring
      _ = (2 * c0) * (A : ℝ) ^ (-x.re) := by rw [hrpow]
  have hlast : ‖f x (B : ℝ)‖ ≤ max 1 ((3 : ℝ) ^ (-x.re)) * (A : ℝ) ^ (-x.re) := by
    rw [norm_f_eq x hBpos]
    exact rpow_le_of_mem_Icc hApos hAB_real hB
  calc ‖(∑ m ∈ Finset.Ico A B, (f x (m : ℝ) - (F x ((m : ℝ) + 1) - F x (m : ℝ)))) + f x (B : ℝ)‖
      ≤ ‖∑ m ∈ Finset.Ico A B, (f x (m : ℝ) - (F x ((m : ℝ) + 1) - F x (m : ℝ)))‖ +
          ‖f x (B : ℝ)‖ := norm_add_le _ _
    _ ≤ (∑ m ∈ Finset.Ico A B, ‖f x (m : ℝ) - (F x ((m : ℝ) + 1) - F x (m : ℝ))‖) +
          ‖f x (B : ℝ)‖ := add_le_add (norm_sum_le _ _) le_rfl
    _ ≤ (2 * c0) * (A : ℝ) ^ (-x.re) + max 1 ((3 : ℝ) ^ (-x.re)) * (A : ℝ) ^ (-x.re) :=
        add_le_add (le_trans hstep hstep2) hlast
    _ = (2 * c0 + max 1 ((3 : ℝ) ^ (-x.re))) * (A : ℝ) ^ (-x.re) := by ring

noncomputable def c (x : ℂ) (n : ℕ) : ℂ :=
  Complex.exp ((1 - x) * (Real.log (a n : ℝ) : ℂ))

lemma norm_c (x : ℂ) (n : ℕ) : ‖c x n‖ = (a n : ℝ) ^ (1 - x.re) := by
  have ha : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast one_le_a n
  rw [c, Complex.norm_exp, Real.rpow_def_of_pos ha]
  congr 1
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma c_ne_zero (x : ℂ) (n : ℕ) : c x n ≠ 0 :=
  Complex.exp_ne_zero _

lemma tendsto_z_div_c (x : ℂ) (hx1 : x ≠ 1) :
    Tendsto (fun n => z x (a n) (a (n + 1)) / c x n) atTop
      (nhds ((Complex.exp (1 - x) - 1) / (1 - x))) := by
  let L : ℂ := (Complex.exp (1 - x) - 1) / (1 - x)
  have hmain_eq (n : ℕ) :
      (F x (a (n + 1) : ℝ) - F x (a n : ℝ)) / c x n =
        (Complex.exp ((1 - x) * (Real.log ((a (n + 1) : ℝ) / (a n : ℝ)) : ℂ)) - 1) / (1 - x) := by
    have ha0 : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast one_le_a n
    have ha1 : (0 : ℝ) < (a (n + 1) : ℝ) := by exact_mod_cast one_le_a (n + 1)
    have hlog : (Real.log ((a (n + 1) : ℝ) / (a n : ℝ)) : ℂ) =
        (Real.log (a (n + 1) : ℝ) : ℂ) - (Real.log (a n : ℝ) : ℂ) := by
      rw [Real.log_div ha1.ne' ha0.ne']
      push_cast
      rfl
    have hc : c x n ≠ 0 := c_ne_zero x n
    have hexp : Complex.exp ((1 - x) * (Real.log (a (n + 1) : ℝ) : ℂ)) =
        Complex.exp ((1 - x) * (Real.log ((a (n + 1) : ℝ) / (a n : ℝ)) : ℂ)) * c x n := by
      rw [hlog, c, ← Complex.exp_add]
      congr 1
      ring
    simp only [F]
    rw [hexp]
    change (Complex.exp ((1 - x) * (Real.log ((a (n + 1) : ℝ) / (a n : ℝ)) : ℂ)) * c x n / (1 - x) -
        c x n / (1 - x)) / c x n = _
    have hne : 1 - x ≠ 0 := sub_ne_zero.2 hx1.symm
    field_simp [hc, hne]
  have hmain_tend : Tendsto (fun n => (F x (a (n + 1) : ℝ) - F x (a n : ℝ)) / c x n) atTop (nhds L) := by
    have hlogc : Tendsto (fun n => (Real.log ((a (n + 1) : ℝ) / (a n : ℝ)) : ℂ)) atTop (nhds 1) := by
      have h := Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_log_a_ratio
      rwa [Complex.ofReal_one] at h
    have hexp : Tendsto (fun n => Complex.exp ((1 - x) * (Real.log ((a (n + 1) : ℝ) / (a n : ℝ)) : ℂ)))
        atTop (nhds (Complex.exp (1 - x))) := by
      have hmul := (tendsto_const_nhds (x := 1 - x)).mul hlogc
      rw [mul_one] at hmul
      exact (Complex.continuous_exp.tendsto (1 - x)).comp hmul
    have hsub := hexp.sub (tendsto_const_nhds (x := (1 : ℂ)))
    have hdiv := hsub.div_const (1 - x)
    exact hdiv.congr fun n => (hmain_eq n).symm
  have hratio_lt : ∀ᶠ n in atTop, (a (n + 1) : ℝ) ≤ 3 * (a n : ℝ) := by
    have hlt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    filter_upwards [(tendsto_a_ratio.eventually (eventually_le_nhds hlt))] with n hn
    have ha0 : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast one_le_a n
    exact (div_le_iff₀ ha0).1 hn
  set M : ℝ := 2 * (‖x‖ * max 1 ((3 : ℝ) ^ (-x.re - 1))) + max 1 ((3 : ℝ) ^ (-x.re))
  have herr_bound : ∀ᶠ n in atTop,
      ‖(z x (a n) (a (n + 1)) - (F x (a (n + 1) : ℝ) - F x (a n : ℝ))) / c x n‖ ≤
        M / (a n : ℝ) := by
    filter_upwards [hratio_lt] with n hn
    have ha0 : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast one_le_a n
    have hbound := sum_error_bound x hx1 (one_le_a n) (le_of_lt (a_lt_a_succ n)) hn
    rw [norm_div, norm_c]
    have hpos : 0 < (a n : ℝ) ^ (1 - x.re) := Real.rpow_pos_of_pos ha0 _
    have hrpow : (a n : ℝ) ^ (-x.re) / (a n : ℝ) ^ (1 - x.re) = 1 / (a n : ℝ) := by
      rw [← Real.rpow_sub ha0]
      have h : -x.re - (1 - x.re) = -1 := by ring
      rw [h, Real.rpow_neg_one, one_div]
    calc ‖z x (a n) (a (n + 1)) - (F x (a (n + 1) : ℝ) - F x (a n : ℝ))‖ / (a n : ℝ) ^ (1 - x.re)
        ≤ (M * (a n : ℝ) ^ (-x.re)) / (a n : ℝ) ^ (1 - x.re) :=
          div_le_div_of_nonneg_right hbound hpos.le
      _ = M * ((a n : ℝ) ^ (-x.re) / (a n : ℝ) ^ (1 - x.re)) := by ring
      _ = M / (a n : ℝ) := by rw [hrpow]; ring
  have herr_tend : Tendsto (fun n => (z x (a n) (a (n + 1)) - (F x (a (n + 1) : ℝ) - F x (a n : ℝ))) / c x n)
      atTop (nhds 0) := by
    have hM : Tendsto (fun n => M / (a n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_a_atTop
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM
      (Eventually.of_forall fun _ => norm_nonneg _) herr_bound
  have hsum := hmain_tend.add herr_tend
  rw [add_zero] at hsum
  refine hsum.congr fun n => ?_
  ring

lemma limit_ne_zero (x : ℂ)
    (hx : ∀ k : ℤ, k ≠ 0 → x ≠ 1 + 2 * k * Real.pi * Complex.I) (hx1 : x ≠ 1) :
    (Complex.exp (1 - x) - 1) / (1 - x) ≠ 0 := by
  intro h
  have hne : 1 - x ≠ 0 := sub_ne_zero.2 hx1.symm
  have hexp : Complex.exp (1 - x) = 1 := by
    have hnum := div_eq_zero_iff.1 h
    rcases hnum with h0 | h0
    · exact sub_eq_zero.1 h0
    · exact absurd h0 hne
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hexp
  by_cases hk0 : k = 0
  · rw [hk0, Int.cast_zero, zero_mul] at hk
    exact hne hk
  · have hnk : -k ≠ 0 := neg_ne_zero.2 hk0
    apply hx (-k) hnk
    rw [Int.cast_neg]
    linear_combination -hk

lemma tendsto_case_ne_one (x : ℂ)
    (hx : ∀ k : ℤ, k ≠ 0 → x ≠ 1 + 2 * k * Real.pi * Complex.I) (hx1 : x ≠ 1) :
    Tendsto (fun n => z x (a n) (a (n + 1)) / z x (a (n + 1)) (a (n + 2))) atTop
      (nhds (Complex.exp (x - 1))) := by
  set L : ℂ := (Complex.exp (1 - x) - 1) / (1 - x)
  have hL : L ≠ 0 := limit_ne_zero x hx hx1
  have h1 : Tendsto (fun n => z x (a n) (a (n + 1)) / c x n) atTop (nhds L) :=
    tendsto_z_div_c x hx1
  have h2 : Tendsto (fun n => z x (a (n + 1)) (a (n + 2)) / c x (n + 1)) atTop (nhds L) :=
    h1.comp (tendsto_add_atTop_nat 1)
  have hq : Tendsto (fun n => (z x (a n) (a (n + 1)) / c x n) /
      (z x (a (n + 1)) (a (n + 2)) / c x (n + 1))) atTop (nhds 1) := by
    have h := h1.div h2 hL
    rwa [div_self hL] at h
  have hc_ratio : Tendsto (fun n => c x n / c x (n + 1)) atTop (nhds (Complex.exp (x - 1))) := by
    have hlogc : Tendsto (fun n => (Real.log ((a (n + 1) : ℝ) / (a n : ℝ)) : ℂ)) atTop (nhds 1) := by
      have h := Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_log_a_ratio
      rwa [Complex.ofReal_one] at h
    have hexp : Tendsto (fun n => Complex.exp ((x - 1) * (Real.log ((a (n + 1) : ℝ) / (a n : ℝ)) : ℂ)))
        atTop (nhds (Complex.exp (x - 1))) := by
      have hmul := (tendsto_const_nhds (x := x - 1)).mul hlogc
      rw [mul_one] at hmul
      exact (Complex.continuous_exp.tendsto (x - 1)).comp hmul
    refine hexp.congr fun n => ?_
    have ha0 : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast one_le_a n
    have ha1 : (0 : ℝ) < (a (n + 1) : ℝ) := by exact_mod_cast one_le_a (n + 1)
    have hlog : (Real.log ((a (n + 1) : ℝ) / (a n : ℝ)) : ℂ) =
        (Real.log (a (n + 1) : ℝ) : ℂ) - (Real.log (a n : ℝ) : ℂ) := by
      rw [Real.log_div ha1.ne' ha0.ne']
      push_cast
      rfl
    rw [c, c, ← Complex.exp_sub, hlog]
    congr 1
    ring
  have hprod : Tendsto (fun n => (c x n / c x (n + 1)) *
      ((z x (a n) (a (n + 1)) / c x n) / (z x (a (n + 1)) (a (n + 2)) / c x (n + 1))))
      atTop (nhds (Complex.exp (x - 1))) := by
    have h := hc_ratio.mul hq
    rwa [mul_one] at h
  refine hprod.congr' ?_
  filter_upwards [h2.eventually_ne hL] with n hn2
  have hc0 : c x n ≠ 0 := c_ne_zero x n
  have hc1 : c x (n + 1) ≠ 0 := c_ne_zero x (n + 1)
  have hz2 : z x (a (n + 1)) (a (n + 2)) ≠ 0 := by
    intro hz0
    apply hn2
    simp [hz0]
  field_simp [hc0, hc1, hz2]

end Gemini3Mo135496

theorem OMA.solution : type_of% @OMA.S_mo_135496.main := by
  intro x hx a z
  change Filter.Tendsto
    (fun n => Gemini3Mo135496.z x (Gemini3Mo135496.a n) (Gemini3Mo135496.a (n + 1)) /
      Gemini3Mo135496.z x (Gemini3Mo135496.a (n + 1)) (Gemini3Mo135496.a (n + 2)))
    Filter.atTop (nhds (Complex.exp (x - 1)))
  by_cases hx1 : x = 1
  · subst hx1
    exact Gemini3Mo135496.tendsto_case_one
  · exact Gemini3Mo135496.tendsto_case_ne_one x hx hx1
