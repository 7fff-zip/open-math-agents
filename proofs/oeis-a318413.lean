import OMAStatements.S_oeis_a318413
import Mathlib

namespace A318

open Finset Filter
open scoped Topology Real

lemma psum_closed (r : ℝ) (C : ℕ) :
    (∑ c ∈ range (C+1), (c:ℝ) * r ^ c) * (1 - r)^2 = r - (C+1) * r^(C+1) + C * r^(C+2) := by
  induction C with
  | zero => simp
  | succ C ih =>
    rw [sum_range_succ, add_mul, ih]; push_cast; ring

lemma one_sub_exp_ge (x : ℝ) (hx : 0 ≤ x) : x * Real.exp (-x/2) ≤ 1 - Real.exp (-x) := by
  have h := Real.self_le_sinh_iff.2 (show 0 ≤ x/2 by linarith)
  rw [Real.sinh_eq] at h
  have e1 : Real.exp (-x/2) * Real.exp (x/2) = 1 := by rw [← Real.exp_add, show -x/2 + x/2 = 0 by ring, Real.exp_zero]
  have e2 : Real.exp (-x/2) * Real.exp (-x/2) = Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
  have e3 : -(x/2) = -x/2 := by ring
  rw [e3] at h
  have hp := Real.exp_pos (-x/2)
  nlinarith

lemma psum_le (x : ℝ) (hx : 0 < x) (C : ℕ) :
    ∑ c ∈ range (C+1), (c:ℝ) * Real.exp (-x) ^ c ≤ 1 / x^2 := by
  set r := Real.exp (-x) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have h := psum_closed r C
  have h1 : (∑ c ∈ range (C+1), (c:ℝ) * r ^ c) * (1 - r)^2 ≤ r := by
    rw [h]
    have : (C:ℝ) * r^(C+2) ≤ (C+1) * r^(C+1) := by
      have : (0:ℝ) ≤ r^(C+1) := by positivity
      have e : r^(C+2) = r * r^(C+1) := by ring
      rw [e]; nlinarith [mul_nonneg (Nat.cast_nonneg C : (0:ℝ) ≤ C) this, mul_nonneg (sub_nonneg.2 hr1.le) this]
    linarith
  have h2 : x^2 * r ≤ (1 - r)^2 := by
    have := one_sub_exp_ge x hx.le
    have e : (x * Real.exp (-x/2))^2 = x^2 * r := by
      rw [mul_pow, hr, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [← e]
    exact pow_le_pow_left₀ (by positivity) this 2
  have hs : 0 ≤ ∑ c ∈ range (C+1), (c:ℝ) * r ^ c := sum_nonneg fun _ _ => by positivity
  rw [le_div_iff₀ (by positivity)]
  have h3 : 0 < (1 - r)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hs]


lemma psum_ge (x : ℝ) (hx : 0 < x) (C : ℕ) :
    Real.exp (-x) * (1 - (C+1) * Real.exp (-x) ^ C) / x^2 ≤ ∑ c ∈ range (C+1), (c:ℝ) * Real.exp (-x) ^ c := by
  set r := Real.exp (-x) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have h := psum_closed r C
  have hs : 0 ≤ ∑ c ∈ range (C+1), (c:ℝ) * r ^ c := sum_nonneg fun _ _ => by positivity
  have hN : r * (1 - (C+1) * r^C) = r - (C+1) * r^(C+1) := by ring
  rw [hN]
  by_cases hneg : r - (C+1) * r^(C+1) ≤ 0
  · have : (r - (C+1) * r^(C+1)) / x^2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg (by positivity)
    linarith
  · push_neg at hneg
    have h1 : r - (C+1) * r^(C+1) ≤ (∑ c ∈ range (C+1), (c:ℝ) * r ^ c) * (1 - r)^2 := by
      rw [h]; have : (0:ℝ) ≤ C * r^(C+2) := by positivity
      linarith
    have h2 : (1 - r)^2 ≤ x^2 := by
      have : 1 - r ≤ x := by have := Real.add_one_le_exp (-x); rw [← hr] at this; linarith
      exact pow_le_pow_left₀ (by linarith) this 2
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hs]

lemma psum_le2 (x : ℝ) (hx : 0 < x) (C : ℕ) :
    ∑ c ∈ range (C+1), (c:ℝ) * Real.exp (-x) ^ c ≤ 4 * Real.exp (-x/2) / x^2 := by
  have h := psum_le (x/2) (by linarith) C
  have e : ∀ c ∈ range (C+1), (c:ℝ) * Real.exp (-x) ^ c ≤ Real.exp (-x/2) * ((c:ℝ) * Real.exp (-(x/2)) ^ c) := by
    intro c _
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      have : Real.exp (c * -x) ≤ Real.exp (-x/2) * Real.exp (c * -(x/2)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.2
        have : (1:ℝ) ≤ c := by exact_mod_cast hc
        nlinarith
      nlinarith [(Nat.cast_nonneg c : (0:ℝ) ≤ c)]
  refine (sum_le_sum e).trans ?_
  rw [← mul_sum]
  calc _ ≤ Real.exp (-x/2) * (1 / (x/2)^2) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by field_simp; ring

noncomputable def phi (x : ℝ) : ℝ := -Real.log (1 - Real.exp (-x))

lemma phi_hasSum (x : ℝ) (hx : 0 < x) :
    HasSum (fun l : ℕ => Real.exp (-x) ^ (l+1) / ((l:ℝ)+1)) (phi x) := by
  have : |Real.exp (-x)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  exact Real.hasSum_pow_div_log_of_abs_lt_one this

noncomputable def z3 : ℝ := ∑' l : ℕ, 1 / ((l:ℝ)+1)^3

lemma z3_hasSum : HasSum (fun l : ℕ => 1 / ((l:ℝ)+1)^3) z3 := by
  have h : Summable (fun n : ℕ => 1 / ((n:ℝ))^3) := by
    simpa using Real.summable_nat_pow_inv.2 (by norm_num : 1 < 3)
  have := (summable_nat_add_iff 1).2 h
  unfold z3
  simpa using this.hasSum


lemma z3_pos : 0 < z3 := by
  have := z3_hasSum
  have h0 : 0 < 1 / (((0:ℕ):ℝ)+1)^3 := by norm_num
  exact lt_of_lt_of_le h0 (le_hasSum this 0 (fun l _ => by positivity))

noncomputable def Tc (C : ℕ) (v : ℝ) : ℝ := ∑ c ∈ range (C+1), (c:ℝ) * phi (c * v)

lemma exp_pow_swap (c l : ℕ) (v : ℝ) :
    Real.exp (-((c:ℝ) * v)) ^ (l+1) = Real.exp (-(((l:ℝ)+1) * v)) ^ c := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring

lemma Tc_hasSum (C : ℕ) (v : ℝ) (hv : 0 < v) :
    HasSum (fun l : ℕ => (1 / ((l:ℝ)+1)) * ∑ c ∈ range (C+1), (c:ℝ) * Real.exp (-(((l:ℝ)+1) * v)) ^ c) (Tc C v) := by
  have h : ∀ c ∈ range (C+1), HasSum (fun l : ℕ => (c:ℝ) * (Real.exp (-((c:ℝ) * v)) ^ (l+1) / ((l:ℝ)+1)))
      ((c:ℝ) * phi (c * v)) := by
    intro c _
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · exact (phi_hasSum (c * v) (by positivity)).mul_left (c:ℝ)
  have := hasSum_sum h
  unfold Tc
  have e : (fun l : ℕ => (1 / ((l:ℝ)+1)) * ∑ c ∈ range (C+1), (c:ℝ) * Real.exp (-(((l:ℝ)+1) * v)) ^ c) =
      fun l : ℕ => ∑ c ∈ range (C+1), (c:ℝ) * (Real.exp (-((c:ℝ) * v)) ^ (l+1) / ((l:ℝ)+1)) := by
    funext l; rw [mul_sum]; refine sum_congr rfl fun c _ => ?_; rw [exp_pow_swap]; ring
  rw [e]; exact this


lemma Tc_le (C : ℕ) (v : ℝ) (hv : 0 < v) : Tc C v ≤ z3 / v^2 := by
  refine hasSum_le (fun l => ?_) (Tc_hasSum C v hv) (z3_hasSum.div_const (v^2))
  have hl : (0:ℝ) < (l:ℝ)+1 := by positivity
  have h := psum_le (((l:ℝ)+1) * v) (by positivity) C
  calc (1 / ((l:ℝ)+1)) * ∑ c ∈ range (C+1), (c:ℝ) * Real.exp (-(((l:ℝ)+1) * v)) ^ c
      ≤ (1 / ((l:ℝ)+1)) * (1 / (((l:ℝ)+1) * v)^2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 / ((l:ℝ)+1)^3 / v^2 := by field_simp

lemma Tc_le2 (C : ℕ) (v : ℝ) (hv : 0 < v) : Tc C v ≤ 4 * z3 * Real.exp (-v/2) / v^2 := by
  have hs : HasSum (fun l : ℕ => 4 * Real.exp (-v/2) * (1 / ((l:ℝ)+1)^3) / v^2) (4 * Real.exp (-v/2) * z3 / v^2) :=
    (z3_hasSum.mul_left (4 * Real.exp (-v/2))).div_const (v^2)
  have e : 4 * z3 * Real.exp (-v/2) / v^2 = 4 * Real.exp (-v/2) * z3 / v^2 := by ring
  rw [e]
  refine hasSum_le (fun l => ?_) (Tc_hasSum C v hv) hs
  have hl : (0:ℝ) < (l:ℝ)+1 := by positivity
  have h := psum_le2 (((l:ℝ)+1) * v) (by positivity) C
  have hl1 : (1:ℝ) ≤ (l:ℝ)+1 := by have : (0:ℝ) ≤ l := Nat.cast_nonneg l; linarith
  have hexp : Real.exp (-(((l:ℝ)+1) * v)/2) ≤ Real.exp (-v/2) := by
    apply Real.exp_le_exp.2; nlinarith
  calc (1 / ((l:ℝ)+1)) * ∑ c ∈ range (C+1), (c:ℝ) * Real.exp (-(((l:ℝ)+1) * v)) ^ c
      ≤ (1 / ((l:ℝ)+1)) * (4 * Real.exp (-(((l:ℝ)+1) * v)/2) / (((l:ℝ)+1) * v)^2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (1 / ((l:ℝ)+1)) * (4 * Real.exp (-v/2) / (((l:ℝ)+1) * v)^2) := by
        gcongr
    _ = 4 * Real.exp (-v/2) * (1 / ((l:ℝ)+1)^3) / v^2 := by field_simp


lemma Tc_ge_aux (C : ℕ) (v : ℝ) (hv : 0 < v) (L : ℕ) (ε : ℝ)
    (hε : ((C:ℝ)+1) * Real.exp (-((C:ℝ) * v)) ≤ ε) :
    (∑ l ∈ range L, 1 / ((l:ℝ)+1)^3 - L * v - ε * z3) / v^2 ≤ Tc C v := by
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  have hF : ∀ l ∈ range L, 1 / ((l:ℝ)+1)^3 * (1 - ((l:ℝ)+1) * v - ε) / v^2 ≤
      (1 / ((l:ℝ)+1)) * ∑ c ∈ range (C+1), (c:ℝ) * Real.exp (-(((l:ℝ)+1) * v)) ^ c := by
    intro l _
    have hl : (0:ℝ) < (l:ℝ)+1 := by positivity
    have hl1 : (1:ℝ) ≤ (l:ℝ)+1 := by have : (0:ℝ) ≤ l := Nat.cast_nonneg l; linarith
    set x := ((l:ℝ)+1) * v with hx
    have hx0 : 0 < x := by positivity
    have h := psum_ge x hx0 C
    have hk : ((C:ℝ)+1) * Real.exp (-x) ^ C ≤ ε := by
      refine le_trans ?_ hε
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have : v ≤ x := by rw [hx]; nlinarith
      nlinarith [(Nat.cast_nonneg C : (0:ℝ) ≤ C)]
    have hk0 : 0 ≤ ((C:ℝ)+1) * Real.exp (-x) ^ C := by positivity
    have he1 : 1 - x ≤ Real.exp (-x) := by have := Real.add_one_le_exp (-x); linarith
    have he2 : Real.exp (-x) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith)
    have h1 : 1 - x - ε ≤ Real.exp (-x) * (1 - ((C:ℝ)+1) * Real.exp (-x) ^ C) := by
      nlinarith [mul_le_mul_of_nonneg_right he2 hk0]
    have h2 : (1 - x - ε) / x^2 ≤ Real.exp (-x) * (1 - ((C:ℝ)+1) * Real.exp (-x) ^ C) / x^2 :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h3 := h2.trans h
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 1 / ((l:ℝ)+1) by positivity)
    refine le_trans (le_of_eq ?_) h4
    rw [hx]; field_simp
  have hsum := sum_le_hasSum (range L) (fun l _ => by positivity) (Tc_hasSum C v hv)
  refine le_trans ?_ hsum
  refine le_trans ?_ (sum_le_sum hF)
  have hA : ∑ l ∈ range L, 1 / ((l:ℝ)+1)^3 ≤ z3 :=
    sum_le_hasSum (range L) (fun l _ => by positivity) z3_hasSum
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have e : ∑ l ∈ range L, 1 / ((l:ℝ)+1)^3 * (1 - ((l:ℝ)+1) * v - ε) =
      ∑ l ∈ range L, 1 / ((l:ℝ)+1)^3 - v * ∑ l ∈ range L, 1 / ((l:ℝ)+1)^2 - ε * ∑ l ∈ range L, 1 / ((l:ℝ)+1)^3 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    have hl : (0:ℝ) < (l:ℝ)+1 := by positivity
    field_simp
  rw [e]
  have hB : ∑ l ∈ range L, 1 / ((l:ℝ)+1)^2 ≤ (L:ℝ) := by
    have : ∑ l ∈ range L, 1 / ((l:ℝ)+1)^2 ≤ ∑ l ∈ range L, (1:ℝ) := by
      refine sum_le_sum fun l _ => ?_
      have hl1 : (1:ℝ) ≤ (l:ℝ)+1 := by have : (0:ℝ) ≤ l := Nat.cast_nonneg l; linarith
      rw [div_le_one (by positivity)]; nlinarith
    simpa using this
  nlinarith [mul_le_mul_of_nonneg_left hB hv.le, mul_le_mul_of_nonneg_left hA hε0]

lemma Tc_ge (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ (C : ℕ) (v : ℝ), 0 < v → v ≤ δ →
    ((C:ℝ)+1) * Real.exp (-((C:ℝ) * v)) ≤ δ → (z3 - ε) / v^2 ≤ Tc C v := by
  have ht := z3_hasSum.tendsto_sum_nat
  obtain ⟨L, hL⟩ := (ht.eventually (lt_mem_nhds (show z3 - ε/3 < z3 by linarith))).exists
  have hz := z3_pos
  refine ⟨min (ε / (3 * (L+1))) (ε / (3 * (z3+1))), by positivity, fun C v hv hvδ hCδ => ?_⟩
  have h := Tc_ge_aux C v hv L _ hCδ
  refine le_trans ?_ h
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : (L:ℝ) * v ≤ ε/3 := by
    have : v ≤ ε / (3 * (L+1)) := hvδ.trans (min_le_left _ _)
    have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg L
    calc (L:ℝ) * v ≤ (L+1) * (ε / (3 * (L+1))) := by nlinarith
      _ = ε/3 := by field_simp
  have h2 : min (ε / (3 * (L+1))) (ε / (3 * (z3+1))) * z3 ≤ ε/3 := by
    have : min (ε / (3 * (L+1))) (ε / (3 * (z3+1))) ≤ ε / (3 * (z3+1)) := min_le_right _ _
    calc _ ≤ ε / (3 * (z3+1)) * z3 := mul_le_mul_of_nonneg_right this hz.le
      _ ≤ ε / (3 * (z3+1)) * (z3 + 1) := by gcongr; linarith
      _ = ε/3 := by field_simp
  nlinarith


lemma icc_range {E : Type*} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) :
    ∑ k ∈ Icc 1 n, f k = ∑ k ∈ range n, f (k+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma dlog_bounds (N : ℕ) (hN : 1 ≤ N) :
    (Real.log N)^2 / 2 ≤ ∑ a ∈ Icc 1 N, (Real.log N - Real.log a) / a ∧
    ∑ a ∈ Icc 1 N, (Real.log N - Real.log a) / a ≤ (Real.log N)^2 / 2 + Real.log N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  set f : ℝ → ℝ := fun x => (Real.log ((M+1 : ℕ) : ℝ) - Real.log x) / x with hf
  have hN0 : (0:ℝ) < ((M+1 : ℕ) : ℝ) := by positivity
  have hanti : AntitoneOn f (Set.Icc 1 (1 + (M:ℝ))) := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    have hyN : Real.log y ≤ Real.log ((M+1 : ℕ) : ℝ) :=
      Real.log_le_log hy0 (by push_cast; linarith)
    have hlxy : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
    simp only [hf]
    calc (Real.log ((M+1 : ℕ) : ℝ) - Real.log y) / y ≤ (Real.log ((M+1 : ℕ) : ℝ) - Real.log x) / y :=
          div_le_div_of_nonneg_right (by linarith) hy0.le
      _ ≤ _ := div_le_div_of_nonneg_left (by
          have : Real.log x ≤ Real.log ((M+1 : ℕ) : ℝ) := hlxy.trans hyN
          linarith) hx0 hxy
  have hint : ∫ x in (1:ℝ)..1 + (M:ℝ), f x = (Real.log ((M+1 : ℕ) : ℝ))^2 / 2 := by
    have e : (1:ℝ) + (M:ℝ) = ((M+1 : ℕ) : ℝ) := by push_cast; ring
    rw [e]
    set LN := Real.log ((M+1 : ℕ) : ℝ) with hLN
    have hd : ∀ x ∈ Set.uIcc (1:ℝ) ((M+1 : ℕ) : ℝ), HasDerivAt (fun x => LN * Real.log x - (Real.log x)^2 / 2) (f x) x := by
      intro x hx
      have hx1 : 1 ≤ x := by
        rw [Set.uIcc_of_le (by push_cast; linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])] at hx; exact hx.1
      have hx0 : x ≠ 0 := by positivity
      have h1 := (Real.hasDerivAt_log hx0).const_mul LN
      have h2 := ((Real.hasDerivAt_log hx0).pow 2).div_const 2
      have h3 : HasDerivAt (fun x => LN * Real.log x - (Real.log x)^2 / 2)
          (LN * x⁻¹ - ((2:ℕ):ℝ) * Real.log x ^ (2 - 1) * x⁻¹ / 2) x := h1.sub h2
      refine h3.congr_deriv ?_
      simp only [hf]; field_simp; ring
    have hc : ContinuousOn f (Set.uIcc (1:ℝ) ((M+1 : ℕ) : ℝ)) := by
      intro x hx
      have hx1 : 1 ≤ x := by
        rw [Set.uIcc_of_le (by push_cast; linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])] at hx; exact hx.1
      have hx0 : x ≠ 0 := by positivity
      simp only [hf]
      exact (ContinuousAt.continuousWithinAt (by fun_prop (disch := exact hx0)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]
    have h0 : Real.log ((M+1:ℕ):ℝ) = LN := hLN.symm
    simp only [Real.log_one, h0]
    ring
  have h1 := hanti.integral_le_sum
  have h2 := hanti.sum_le_integral
  rw [hint] at h1 h2
  have key : ∑ a ∈ Icc 1 (M+1), (Real.log ((M+1:ℕ):ℝ) - Real.log a) / a = ∑ k ∈ range (M+1), f ((k+1:ℕ):ℝ) :=
    icc_range (fun a : ℕ => f a) (M+1)
  rw [key]
  have hnn : ∀ k ∈ range (M+1), 0 ≤ f ((k+1:ℕ):ℝ) := by
    intro k hk
    have hk' : k < M + 1 := mem_range.1 hk
    have : Real.log ((k+1:ℕ):ℝ) ≤ Real.log ((M+1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k+1 ≤ M+1))
    exact div_nonneg (by linarith) (by positivity)
  constructor
  · refine h1.trans ?_
    have e : ∑ i ∈ range M, f (1 + (i:ℝ)) = ∑ i ∈ range M, f ((i+1:ℕ):ℝ) := by
      refine sum_congr rfl fun i _ => ?_
      congr 1; push_cast; ring
    rw [e]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) (fun i hi _ => hnn i hi)
  · rw [sum_range_succ' (fun k : ℕ => f ((k+1:ℕ):ℝ))]
    have e : ∑ i ∈ range M, f (1 + ((i+1:ℕ):ℝ)) = ∑ i ∈ range M, f ((i+1+1:ℕ):ℝ) := by
      refine sum_congr rfl fun i _ => ?_
      congr 1; push_cast; ring
    rw [e] at h2
    have h0 : f (((0:ℕ)+1:ℕ):ℝ) = Real.log ((M+1 : ℕ) : ℝ) := by simp [hf]
    rw [h0]
    linarith


lemma harm (m : ℕ) : ∑ j ∈ Icc 1 m, 1 / (j:ℝ) = (harmonic m : ℝ) := by
  rw [harmonic_eq_sum_Icc]; push_cast
  exact sum_congr rfl fun j _ => by rw [one_div]

noncomputable def D (N : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, if a * b ≤ N then 1 / ((a:ℝ) * b) else 0

lemma inner_ite (N a : ℕ) (ha : 1 ≤ a) :
    ∑ b ∈ Icc 1 N, (if a * b ≤ N then 1 / ((a:ℝ) * b) else 0) = (1 / (a:ℝ)) * (harmonic (N / a) : ℝ) := by
  rw [← sum_filter]
  have hf : (Icc 1 N).filter (fun b => a * b ≤ N) = Icc 1 (N / a) := by
    ext b
    simp only [mem_filter, mem_Icc]
    rw [Nat.le_div_iff_mul_le (by omega)]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, by rw [mul_comm]; exact h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, by rw [mul_comm]; exact h3⟩
      calc b ≤ b * a := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ N := h3
  rw [hf, ← harm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [one_div_mul_one_div]

lemma D_eq (N : ℕ) : D N = ∑ a ∈ Icc 1 N, (1 / (a:ℝ)) * (harmonic (N / a) : ℝ) := by
  unfold D
  refine sum_congr rfl fun a ha => ?_
  exact inner_ite N a (mem_Icc.1 ha).1

lemma D_bounds (N : ℕ) (hN : 1 ≤ N) :
    (Real.log N)^2 / 2 ≤ D N ∧ D N ≤ (Real.log N)^2 / 2 + 2 * Real.log N + 1 := by
  obtain ⟨d1, d2⟩ := dlog_bounds N hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  rw [D_eq]
  constructor
  · refine d1.trans (sum_le_sum fun a ha => ?_)
    obtain ⟨ha1, haN⟩ := mem_Icc.1 ha
    have ha0 : (0:ℝ) < a := by exact_mod_cast ha1
    have h := log_le_harmonic_floor ((N:ℝ) / a) (by positivity)
    rw [Nat.floor_div_eq_div, Real.log_div hN0.ne' ha0.ne'] at h
    have h' : Real.log N - Real.log a ≤ (harmonic (N / a) : ℝ) := by
      have : ((harmonic (N / a) : ℚ) : ℝ) = (harmonic (N / a) : ℝ) := rfl
      exact h
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  · have hb : ∀ a ∈ Icc 1 N, (1 / (a:ℝ)) * (harmonic (N / a) : ℝ) ≤ 1 / (a:ℝ) + (Real.log N - Real.log a) / a := by
      intro a ha
      obtain ⟨ha1, haN⟩ := mem_Icc.1 ha
      have ha0 : (0:ℝ) < a := by exact_mod_cast ha1
      have h := harmonic_le_one_add_log (N / a)
      have hq : 0 < N / a := Nat.div_pos haN (by omega)
      have hq0 : (0:ℝ) < ((N / a : ℕ) : ℝ) := by exact_mod_cast hq
      have hle : ((N / a : ℕ) : ℝ) ≤ (N:ℝ) / a := Nat.cast_div_le
      have hl := Real.log_le_log hq0 hle
      rw [Real.log_div hN0.ne' ha0.ne'] at hl
      have h' : (harmonic (N / a) : ℝ) ≤ 1 + (Real.log N - Real.log a) := by
        have : ((harmonic (N / a) : ℚ) : ℝ) ≤ 1 + Real.log ((N / a : ℕ) : ℝ) := h
        linarith
      calc (1 / (a:ℝ)) * (harmonic (N / a) : ℝ) ≤ (1 / (a:ℝ)) * (1 + (Real.log N - Real.log a)) :=
            mul_le_mul_of_nonneg_left h' (by positivity)
        _ = _ := by field_simp
    refine (sum_le_sum hb).trans ?_
    rw [sum_add_distrib, harm]
    have := harmonic_le_one_add_log N
    have h3 : (harmonic N : ℝ) ≤ 1 + Real.log N := by exact_mod_cast this
    linarith


lemma filter_eq_Icc (N a : ℕ) (ha : 1 ≤ a) : (Icc 1 N).filter (fun b => a * b ≤ N) = Icc 1 (N / a) := by
  ext b
  simp only [mem_filter, mem_Icc]
  rw [Nat.le_div_iff_mul_le (by omega)]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, by rw [mul_comm]; exact h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨⟨h1, ?_⟩, by rw [mul_comm]; exact h3⟩
    calc b ≤ b * a := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ N := h3

lemma div_swap (n : ℕ) (H : ℕ → ℕ → ℝ) :
    ∑ m ∈ Icc 1 n, ∑ e ∈ Nat.divisors m, H e m = ∑ e ∈ Icc 1 n, ∑ c ∈ Icc 1 (n / e), H e (e * c) := by
  have h1 : ∑ m ∈ Icc 1 n, ∑ e ∈ Nat.divisors m, H e m =
      ∑ e ∈ Icc 1 n, ∑ m ∈ (Icc 1 n).filter (fun m => e ∣ m), H e m := by
    refine Finset.sum_comm' ?_
    intro m e
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, hd, _⟩
      exact ⟨⟨⟨h1, h2⟩, hd⟩, Nat.pos_of_dvd_of_pos hd h1, (Nat.le_of_dvd h1 hd).trans h2⟩
    · rintro ⟨⟨⟨h1, h2⟩, hd⟩, _, _⟩
      exact ⟨⟨h1, h2⟩, hd, by omega⟩
  rw [h1]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨he1, hen⟩ := mem_Icc.1 he
  symm
  refine sum_nbij (fun c => e * c) ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hc1, hc2⟩ := mem_Icc.1 hc
    have := (Nat.le_div_iff_mul_le (by omega)).1 hc2
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨Nat.mul_pos (by omega) hc1, by linarith [mul_comm c e]⟩, dvd_mul_right _ _⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left (by omega) hab
  · intro m hm
    simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hm
    obtain ⟨⟨m1, m2⟩, ⟨q, rfl⟩⟩ := hm
    have hq : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp at m1
      · exact hq
    refine ⟨q, ?_, rfl⟩
    simp only [coe_Icc, Set.mem_Icc]
    exact ⟨hq, (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [mul_comm e q])⟩
  · intro c _; rfl

lemma tau3_sum (n : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Icc 1 n, (OMA.S_oeis_a318413.tau3 m : ℝ) * f m =
      ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n, if a * b ≤ n then ∑ c ∈ Icc 1 (n / (a * b)), f (a * b * c) else 0 := by
  have s1 : ∑ m ∈ Icc 1 n, (OMA.S_oeis_a318413.tau3 m : ℝ) * f m =
      ∑ m ∈ Icc 1 n, ∑ e ∈ Nat.divisors m, ((Nat.divisors e).card : ℝ) * f m := by
    refine sum_congr rfl fun m _ => ?_
    unfold OMA.S_oeis_a318413.tau3
    push_cast
    rw [sum_mul]
  rw [s1, div_swap n (fun e m => ((Nat.divisors e).card : ℝ) * f m)]
  have s2 : ∀ e ∈ Icc 1 n, ∑ c ∈ Icc 1 (n / e), ((Nat.divisors e).card : ℝ) * f (e * c) =
      ∑ a ∈ Nat.divisors e, ∑ c ∈ Icc 1 (n / e), f (e * c) := by
    intro e _
    rw [sum_const, nsmul_eq_mul, ← mul_sum]
  rw [sum_congr rfl s2]
  rw [div_swap n (fun a e => ∑ c ∈ Icc 1 (n / e), f (e * c))]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨ha1, han⟩ := mem_Icc.1 ha
  symm
  rw [← sum_filter, filter_eq_Icc n a ha1]


lemma phi_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ phi x := by
  unfold phi
  have h1 : Real.exp (-x) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith)
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · have h2 : 0 < 1 - Real.exp (-x) := by
      have : Real.exp (-x) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
      linarith
    have : Real.log (1 - Real.exp (-x)) ≤ 0 := Real.log_nonpos h2.le (by linarith [Real.exp_pos (-x)])
    linarith

lemma Tc_nonneg (C : ℕ) (v : ℝ) (hv : 0 ≤ v) : 0 ≤ Tc C v :=
  sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg c) (phi_nonneg _ (by positivity))

lemma Tc_icc (C : ℕ) (v : ℝ) : Tc C v = ∑ c ∈ Icc 1 C, (c:ℝ) * phi (c * v) := by
  unfold Tc
  rw [icc_range, sum_range_succ']
  simp

noncomputable def Sn (n : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Icc 1 n, ((m * OMA.S_oeis_a318413.tau3 m : ℕ) : ℝ) * phi (m * t)

lemma Sn_eq (n : ℕ) (t : ℝ) : Sn n t =
    ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n, if a * b ≤ n then ((a:ℝ) * b) * Tc (n / (a * b)) (a * b * t) else 0 := by
  unfold Sn
  have e : ∀ m ∈ Icc 1 n, ((m * OMA.S_oeis_a318413.tau3 m : ℕ) : ℝ) * phi (m * t) =
      (OMA.S_oeis_a318413.tau3 m : ℝ) * ((m:ℝ) * phi (m * t)) := by
    intro m _; push_cast; ring
  rw [sum_congr rfl e, tau3_sum n (fun m => (m:ℝ) * phi (m * t))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rw [Tc_icc, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    have : ((a * b * c : ℕ) : ℝ) * t = (c:ℝ) * (a * b * t) := by push_cast; ring
    rw [this]; push_cast; ring
  · rfl


lemma rect_le (g : ℕ → ℕ → ℝ) (hg : ∀ a b, 0 ≤ g a b) (K K' : ℕ) (h : K ≤ K') :
    ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, g a b ≤ ∑ a ∈ Icc 1 K', ∑ b ∈ Icc 1 K', g a b := by
  calc ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, g a b ≤ ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K', g a b :=
        sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) (fun b _ _ => hg a b)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h)
        (fun a _ _ => sum_nonneg fun b _ => hg a b)

lemma rect_eq (g : ℕ → ℕ → ℝ) (M K : ℕ) (hMK : M ≤ K)
    (hz : ∀ a b, 1 ≤ a → 1 ≤ b → (M < a ∨ M < b) → g a b = 0) :
    ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, g a b = ∑ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M, g a b := by
  have h1 : ∀ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, g a b = ∑ b ∈ Icc 1 M, g a b := by
    intro a ha
    symm
    refine sum_subset (Icc_subset_Icc le_rfl hMK) fun b hb hb2 => ?_
    simp only [mem_Icc, not_and, not_le] at hb hb2
    exact hz a b (mem_Icc.1 ha).1 hb.1 (Or.inr (hb2 hb.1))
  rw [sum_congr rfl h1]
  symm
  refine sum_subset (Icc_subset_Icc le_rfl hMK) fun a ha ha2 => ?_
  simp only [mem_Icc, not_and, not_le] at ha ha2
  exact sum_eq_zero fun b hb => hz a b ha.1 (mem_Icc.1 hb).1 (Or.inl (ha2 ha.1))

noncomputable def gite (M : ℕ) (a b : ℕ) : ℝ := if a * b ≤ M then 1 / ((a:ℝ) * b) else 0

lemma gite_nonneg (M a b : ℕ) : 0 ≤ gite M a b := by unfold gite; split_ifs <;> positivity

lemma gite_zero (M : ℕ) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : M < a ∨ M < b) : gite M a b = 0 := by
  unfold gite
  rw [if_neg]
  rintro hab
  rcases h with h | h
  · have : a ≤ a * b := Nat.le_mul_of_pos_right _ hb
    omega
  · have : b ≤ a * b := Nat.le_mul_of_pos_left _ ha
    omega

lemma D_gite (M : ℕ) : D M = ∑ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M, gite M a b := rfl

lemma gite_le_D (M n : ℕ) : ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n, gite M a b ≤ D M := by
  rw [D_gite]
  calc _ ≤ ∑ a ∈ Icc 1 (max n M), ∑ b ∈ Icc 1 (max n M), gite M a b := rect_le _ (gite_nonneg M) _ _ (le_max_left _ _)
    _ = _ := rect_eq _ M _ (le_max_right _ _) (gite_zero M)

lemma gite_eq_D (M n : ℕ) (h : M ≤ n) : ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n, gite M a b = D M := by
  rw [D_gite]; exact rect_eq _ M _ h (gite_zero M)

lemma harm_sq (n : ℕ) : ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n, 1 / ((a:ℝ) * b) = ((harmonic n : ℚ) : ℝ)^2 := by
  rw [sq, ← harm, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [one_div_mul_one_div]


lemma Sn_le (n M : ℕ) (t : ℝ) (ht : 0 < t) :
    Sn n t ≤ z3 / t^2 * (D M + 4 * Real.exp (-((M:ℝ) * t / 2)) * ((harmonic n : ℚ) : ℝ)^2) := by
  have hz := z3_pos
  rw [Sn_eq]
  have hterm : ∀ a ∈ Icc 1 n, ∀ b ∈ Icc 1 n,
      (if a * b ≤ n then ((a:ℝ) * b) * Tc (n / (a * b)) (a * b * t) else 0) ≤
      z3 / t^2 * (gite M a b + 4 * Real.exp (-((M:ℝ) * t / 2)) * (1 / ((a:ℝ) * b))) := by
    intro a ha b hb
    have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (mem_Icc.1 ha).1
    have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (mem_Icc.1 hb).1
    have hab : (0:ℝ) < (a:ℝ) * b := by positivity
    have hg := gite_nonneg M a b
    have hE : 0 ≤ 4 * Real.exp (-((M:ℝ) * t / 2)) * (1 / ((a:ℝ) * b)) := by positivity
    have hzt : 0 ≤ z3 / t^2 := by positivity
    split_ifs with h
    · have hv : 0 < (a:ℝ) * b * t := by positivity
      by_cases hM : a * b ≤ M
      · have h1 := Tc_le (n / (a * b)) _ hv
        have e : gite M a b = 1 / ((a:ℝ) * b) := by unfold gite; rw [if_pos hM]
        have h2 : ((a:ℝ) * b) * Tc (n / (a * b)) (a * b * t) ≤ ((a:ℝ) * b) * (z3 / ((a:ℝ) * b * t)^2) :=
          mul_le_mul_of_nonneg_left h1 hab.le
        have e2 : ((a:ℝ) * b) * (z3 / ((a:ℝ) * b * t)^2) = z3 / t^2 * gite M a b := by
          rw [e]; field_simp
        refine h2.trans ?_
        rw [e2]
        exact mul_le_mul_of_nonneg_left (by linarith) hzt
      · have h1 := Tc_le2 (n / (a * b)) _ hv
        have e : gite M a b = 0 := by unfold gite; rw [if_neg hM]
        have h2 : ((a:ℝ) * b) * Tc (n / (a * b)) (a * b * t) ≤
            ((a:ℝ) * b) * (4 * z3 * Real.exp (-((a:ℝ) * b * t) / 2) / ((a:ℝ) * b * t)^2) :=
          mul_le_mul_of_nonneg_left h1 hab.le
        have e2 : ((a:ℝ) * b) * (4 * z3 * Real.exp (-((a:ℝ) * b * t) / 2) / ((a:ℝ) * b * t)^2) =
            z3 / t^2 * (4 * Real.exp (-((a:ℝ) * b * t) / 2) * (1 / ((a:ℝ) * b))) := by
          field_simp
        have hMab : (M:ℝ) ≤ (a:ℝ) * b := by exact_mod_cast (by omega : M ≤ a * b)
        have hex : Real.exp (-((a:ℝ) * b * t) / 2) ≤ Real.exp (-((M:ℝ) * t / 2)) := by
          apply Real.exp_le_exp.2
          nlinarith
        refine h2.trans ?_
        rw [e2, e, zero_add]
        refine mul_le_mul_of_nonneg_left ?_ hzt
        have : (0:ℝ) ≤ 1 / ((a:ℝ) * b) := by positivity
        nlinarith
    · exact mul_nonneg hzt (add_nonneg hg hE)
  calc _ ≤ ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n,
        z3 / t^2 * (gite M a b + 4 * Real.exp (-((M:ℝ) * t / 2)) * (1 / ((a:ℝ) * b))) :=
        sum_le_sum fun a ha => sum_le_sum fun b hb => hterm a ha b hb
    _ = z3 / t^2 * (∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n, gite M a b +
          4 * Real.exp (-((M:ℝ) * t / 2)) * ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 n, 1 / ((a:ℝ) * b)) := by
        simp only [← mul_sum, sum_add_distrib]
    _ ≤ _ := by
        rw [harm_sq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := gite_le_D M n
        linarith


lemma Sn_ge (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ (n N : ℕ) (t : ℝ), 0 < t → N ≤ n → (N:ℝ) * t ≤ δ →
    ((n:ℝ) + 1) * Real.exp δ * Real.exp (-((n:ℝ) * t)) ≤ δ → (z3 - ε) / t^2 * D N ≤ Sn n t := by
  obtain ⟨δ, hδ, hT⟩ := Tc_ge ε hε
  refine ⟨δ, hδ, fun n N t ht hNn hNt hC => ?_⟩
  rw [Sn_eq, ← gite_eq_D N n hNn, mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_sum]
  refine sum_le_sum fun b hb => ?_
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (mem_Icc.1 ha).1
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (mem_Icc.1 hb).1
  have hab : (0:ℝ) < (a:ℝ) * b := by positivity
  by_cases hN : a * b ≤ N
  · have hn : a * b ≤ n := hN.trans hNn
    rw [if_pos hn]
    have e : gite N a b = 1 / ((a:ℝ) * b) := by unfold gite; rw [if_pos hN]
    have hv : 0 < (a:ℝ) * b * t := by positivity
    have habN : (a:ℝ) * b ≤ N := by exact_mod_cast hN
    have hvδ : (a:ℝ) * b * t ≤ δ := by nlinarith
    have habn : 0 < a * b := Nat.mul_pos (by exact_mod_cast ha1) (by exact_mod_cast hb1)
    have hdiv : (n:ℝ) ≤ ((((n / (a * b) : ℕ)):ℝ) + 1) * ((a:ℝ) * b) := by
      have := Nat.lt_div_mul_add (a := n) (b := a * b) habn
      have h3 : n ≤ (n / (a * b) + 1) * (a * b) := by rw [add_mul, one_mul]; omega
      exact_mod_cast h3
    have hCn : (((n / (a * b) : ℕ)):ℝ) ≤ n := by exact_mod_cast Nat.div_le_self _ _
    set C := n / (a * b) with hCdef
    have hexp : Real.exp (-((C:ℝ) * ((a:ℝ) * b * t))) ≤ Real.exp δ * Real.exp (-((n:ℝ) * t)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_right hdiv ht.le
      nlinarith
    have hcond : ((C:ℝ) + 1) * Real.exp (-((C:ℝ) * ((a:ℝ) * b * t))) ≤ δ := by
      refine le_trans ?_ hC
      calc ((C:ℝ) + 1) * Real.exp (-((C:ℝ) * ((a:ℝ) * b * t))) ≤ ((n:ℝ) + 1) * (Real.exp δ * Real.exp (-((n:ℝ) * t))) :=
            mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    have h1 := hT C ((a:ℝ) * b * t) hv hvδ hcond
    have h2 := mul_le_mul_of_nonneg_left h1 hab.le
    refine le_trans (le_of_eq ?_) h2
    rw [e]; field_simp
  · have e : gite N a b = 0 := by unfold gite; rw [if_neg hN]
    rw [e, mul_zero]
    split_ifs
    · exact mul_nonneg hab.le (Tc_nonneg _ _ (by positivity))
    · exact le_rfl


/-! ### scaling sequences -/

lemma log_div_tendsto : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero

lemma logn_atTop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

noncomputable def ell (n : ℕ) : ℝ := Real.log n / 3

lemma ell_atTop : Tendsto ell atTop atTop := by
  unfold ell
  exact logn_atTop.atTop_div_const (by norm_num)

lemma ell_pos {n : ℕ} (hn : 2 ≤ n) : 0 < ell n := by
  unfold ell
  have : (0:ℝ) < Real.log n := Real.log_pos (by exact_mod_cast hn)
  linarith

noncomputable def sn (n : ℕ) : ℝ := (z3 * ell n ^ 2 / n) ^ ((1:ℝ)/3)

lemma sn_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sn n := by
  have := z3_pos; have := ell_pos hn
  have : (0:ℝ) < n := by positivity
  exact Real.rpow_pos_of_pos (by positivity) _

lemma sn_cube {n : ℕ} (hn : 2 ≤ n) : sn n ^ 3 * n = z3 * ell n ^ 2 := by
  have := z3_pos; have := ell_pos hn
  have hn0 : (0:ℝ) < n := by positivity
  have h0 : 0 ≤ z3 * ell n ^ 2 / n := by positivity
  unfold sn
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num
  field_simp

noncomputable def Vn (n : ℕ) : ℝ := n * sn n / 2

lemma Vn_sq {n : ℕ} (hn : 2 ≤ n) : Vn n * sn n ^ 2 = z3 * ell n ^ 2 / 2 := by
  unfold Vn
  have := sn_cube hn
  linear_combination (1/2) * this

lemma Vn_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Vn n := by
  unfold Vn
  have := sn_pos hn
  have : (0:ℝ) < n := by positivity
  positivity

lemma sn_zero : Tendsto sn atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log n ^ 2 / (1 * (n:ℝ) + 0)) atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => z3 * ell n ^ 2 / n) atTop (𝓝 0) := by
    have := h1.const_mul (z3 / 9)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    unfold ell; ring
  have h3 := h2.rpow_const (p := (1:ℝ)/3) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num)] at h3
  exact h3


lemma logell_div : Tendsto (fun n : ℕ => Real.log (ell n) / ell n) atTop (𝓝 0) :=
  log_div_tendsto.comp ell_atTop

lemma inv_ell : Tendsto (fun n : ℕ => 1 / ell n) atTop (𝓝 0) :=
  ell_atTop.const_div_atTop 1 |>.congr fun n => rfl

lemma log_ratio (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log (1 / (c * sn n)) / ell n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 + (-Real.log c - Real.log z3 / 3) * (1 / ell n) - (2/3) * (Real.log (ell n) / ell n))
      atTop (𝓝 (1 + (-Real.log c - Real.log z3 / 3) * 0 - (2/3) * 0)) :=
    (tendsto_const_nhds.add (inv_ell.const_mul _)).sub (logell_div.const_mul _)
  simp only [mul_zero, add_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hz := z3_pos
  have he := ell_pos hn
  have hs := sn_pos hn
  have hn0 : (0:ℝ) < n := by positivity
  have hlogs : Real.log (sn n) = (1/3) * (Real.log z3 + 2 * Real.log (ell n) - Real.log n) := by
    unfold sn
    rw [Real.log_rpow (by positivity), Real.log_div (by positivity) hn0.ne', Real.log_mul hz.ne' (by positivity),
      Real.log_pow]
    push_cast; ring
  have hln : Real.log n = 3 * ell n := by unfold ell; ring
  rw [show 1 / (c * sn n) = (c * sn n)⁻¹ from one_div _, Real.log_inv, Real.log_mul hc.ne' hs.ne', hlogs, hln]
  field_simp
  ring

lemma loglog_ell : Tendsto (fun n : ℕ => Real.log (Real.log n) / ell n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.log 3 * (1 / ell n) + Real.log (ell n) / ell n) atTop (𝓝 (Real.log 3 * 0 + 0)) :=
    (inv_ell.const_mul _).add logell_div
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have he := ell_pos hn
  have hln : Real.log n = 3 * ell n := by unfold ell; ring
  rw [hln, Real.log_mul (by norm_num) he.ne']
  field_simp

lemma Vn_ge {n : ℕ} (hn : 2 ≤ n) (hs : sn n ≤ 1) : z3 * ell n ^ 2 / 2 ≤ Vn n := by
  have h := Vn_sq hn
  have hp := sn_pos hn
  have hV := Vn_pos hn
  have : sn n ^ 2 ≤ 1 := by nlinarith
  nlinarith

lemma Vn_atTop : Tendsto Vn atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => z3 * ell n ^ 2 / 2) atTop atTop := by
    have := (tendsto_pow_atTop (n := 2) (by norm_num)).comp ell_atTop
    exact (this.const_mul_atTop z3_pos).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop 2, sn_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn hs
  exact Vn_ge hn hs

lemma logn_V : Tendsto (fun n : ℕ => Real.log n / Vn n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 6 / z3 * (1 / ell n)) atTop (𝓝 (6 / z3 * 0)) := inv_ell.const_mul _
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have := Vn_pos hn
    have : (0:ℝ) < Real.log n := Real.log_pos (by exact_mod_cast hn)
    positivity
  · filter_upwards [eventually_ge_atTop 2, sn_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn hs
    have h1 := Vn_ge hn hs
    have he := ell_pos hn
    have hz := z3_pos
    have hln : Real.log n = 3 * ell n := by unfold ell; ring
    rw [hln, div_le_iff₀ (Vn_pos hn)]
    have : 6 / z3 * (1 / ell n) * Vn n ≥ 6 / z3 * (1 / ell n) * (z3 * ell n ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : 6 / z3 * (1 / ell n) * (z3 * ell n ^ 2 / 2) = 3 * ell n := by field_simp; norm_num
    linarith


/-! ### upper bound for Sn at the scale -/

noncomputable def Eps (n : ℕ) : ℝ := Real.exp (-(Real.log n / 2))

lemma Eps_zero : Tendsto Eps atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (logn_atTop.atTop_div_const (by norm_num))

noncomputable def Mn (c : ℝ) (n : ℕ) : ℕ := ⌈Real.log n / (c * sn n)⌉₊

lemma log_ge_one {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma logM_ratio (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log (Mn c n) / ell n) atTop (𝓝 1) := by
  have hup : Tendsto (fun n : ℕ => Real.log 2 * (1 / ell n) + Real.log (Real.log n) / ell n +
      Real.log (1 / (c * sn n)) / ell n) atTop (𝓝 (Real.log 2 * 0 + 0 + 1)) :=
    ((inv_ell.const_mul _).add loglog_ell).add (log_ratio c hc)
  rw [mul_zero, zero_add, zero_add] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (log_ratio c hc) hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have he := ell_pos (by omega : 2 ≤ n)
    have hs := sn_pos (by omega : 2 ≤ n)
    have hl1 := log_ge_one hn
    apply div_le_div_of_nonneg_right _ he.le
    have hx : Real.log n / (c * sn n) ≤ (Mn c n : ℝ) := Nat.le_ceil _
    have h1 : 1 / (c * sn n) ≤ Real.log n / (c * sn n) :=
      div_le_div_of_nonneg_right hl1 (by positivity)
    exact Real.log_le_log (by positivity) (h1.trans hx)
  · filter_upwards [eventually_ge_atTop 3, sn_zero.eventually (ge_mem_nhds (show (0:ℝ) < 1 / c by positivity))]
      with n hn hsn
    have he := ell_pos (by omega : 2 ≤ n)
    have hs := sn_pos (by omega : 2 ≤ n)
    have hl1 := log_ge_one hn
    have hct : c * sn n ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hsn hc.le
      rwa [mul_one_div_cancel hc.ne'] at this
    have hx1 : 1 ≤ Real.log n / (c * sn n) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hM : (Mn c n : ℝ) ≤ 2 * (Real.log n * (1 / (c * sn n))) := by
      have := Nat.ceil_lt_add_one (show 0 ≤ Real.log n / (c * sn n) by positivity)
      have e : Real.log n * (1 / (c * sn n)) = Real.log n / (c * sn n) := by ring
      rw [e]
      unfold Mn; linarith
    have hM0 : (0:ℝ) < Mn c n := by
      have : 0 < Mn c n := Nat.ceil_pos.2 (by positivity)
      exact_mod_cast this
    have hl := Real.log_le_log hM0 hM
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity)] at hl
    have hlogpos : 0 < Real.log n := by linarith
    have : Real.log (Mn c n) / ell n ≤ (Real.log 2 + Real.log (Real.log n) + Real.log (1 / (c * sn n))) / ell n :=
      div_le_div_of_nonneg_right (by linarith) he.le
    refine this.trans (le_of_eq ?_)
    field_simp

noncomputable def U (c : ℝ) (n : ℕ) : ℝ :=
  2 / (c^2 * ell n ^ 2) * ((Real.log (Mn c n))^2 / 2 + 2 * Real.log (Mn c n) + 1 + 4 * Eps n * (1 + Real.log n)^2)

lemma U_tendsto (c : ℝ) (hc : 0 < c) : Tendsto (U c) atTop (𝓝 (1 / c^2)) := by
  have hr := logM_ratio c hc
  have h : Tendsto (fun n : ℕ => 1 / c^2 * ((Real.log (Mn c n) / ell n)^2 + 4 * (Real.log (Mn c n) / ell n) * (1 / ell n) +
      2 * (1 / ell n)^2 + 8 * Eps n * (1 / ell n + 3)^2)) atTop
      (𝓝 (1 / c^2 * (1^2 + 4 * 1 * 0 + 2 * 0^2 + 8 * 0 * (0 + 3)^2))) :=
    Tendsto.const_mul _ (((hr.pow 2).add ((hr.const_mul 4).mul inv_ell)).add (inv_ell.pow 2 |>.const_mul 2) |>.add
      ((Eps_zero.const_mul 8).mul ((inv_ell.add_const 3).pow 2)))
  rw [show 1 / c^2 * (1^2 + 4 * 1 * 0 + 2 * 0^2 + 8 * 0 * (0 + 3)^2) = 1 / c^2 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have he := ell_pos hn
  have hln : Real.log n = 3 * ell n := by unfold ell; ring
  unfold U
  rw [hln]
  field_simp
  ring

lemma upper_F (c : ℝ) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, Sn n (c * sn n) / Vn n ≤ U c n := by
  filter_upwards [eventually_ge_atTop 3, sn_zero.eventually (ge_mem_nhds (show (0:ℝ) < 1 / c by positivity))]
    with n hn _
  have hn2 : 2 ≤ n := by omega
  have he := ell_pos hn2
  have hs := sn_pos hn2
  have hV := Vn_pos hn2
  have hl1 := log_ge_one hn
  set t := c * sn n with ht
  have ht0 : 0 < t := by positivity
  have hM1 : 1 ≤ Mn c n := Nat.ceil_pos.2 (by positivity)
  have hMt : Real.log n ≤ (Mn c n : ℝ) * t := by
    have : Real.log n / t ≤ (Mn c n : ℝ) := Nat.le_ceil _
    rwa [div_le_iff₀ ht0] at this
  have h1 := Sn_le n (Mn c n) t ht0
  have hD := (D_bounds (Mn c n) hM1).2
  have hexp : Real.exp (-((Mn c n : ℝ) * t / 2)) ≤ Eps n := by
    unfold Eps; apply Real.exp_le_exp.2; linarith
  have hH0 : (0:ℝ) ≤ ((harmonic n : ℚ) : ℝ) := by exact_mod_cast (harmonic_pos (by omega)).le
  have hH : ((harmonic n : ℚ) : ℝ) ≤ 1 + Real.log n := by exact_mod_cast harmonic_le_one_add_log n
  have hH2 : ((harmonic n : ℚ) : ℝ)^2 ≤ (1 + Real.log n)^2 := pow_le_pow_left₀ hH0 hH 2
  have hB : D (Mn c n) + 4 * Real.exp (-((Mn c n : ℝ) * t / 2)) * ((harmonic n : ℚ) : ℝ)^2 ≤
      (Real.log (Mn c n))^2 / 2 + 2 * Real.log (Mn c n) + 1 + 4 * Eps n * (1 + Real.log n)^2 := by
    have : 4 * Real.exp (-((Mn c n : ℝ) * t / 2)) * ((harmonic n : ℚ) : ℝ)^2 ≤ 4 * Eps n * (1 + Real.log n)^2 := by
      apply mul_le_mul (by linarith) hH2 (by positivity) (by unfold Eps; positivity)
    linarith
  have hz := z3_pos
  have h2 : Sn n t ≤ z3 / t^2 * ((Real.log (Mn c n))^2 / 2 + 2 * Real.log (Mn c n) + 1 + 4 * Eps n * (1 + Real.log n)^2) :=
    h1.trans (mul_le_mul_of_nonneg_left hB (by positivity))
  have hq := Vn_sq hn2
  have hid : z3 / t^2 / Vn n = 2 / (c^2 * ell n ^ 2) := by
    rw [ht]
    field_simp
    linear_combination (-2) * hq
  calc Sn n t / Vn n ≤ z3 / t^2 * ((Real.log (Mn c n))^2 / 2 + 2 * Real.log (Mn c n) + 1 + 4 * Eps n * (1 + Real.log n)^2) / Vn n :=
        div_le_div_of_nonneg_right h2 hV.le
    _ = (z3 / t^2 / Vn n) * ((Real.log (Mn c n))^2 / 2 + 2 * Real.log (Mn c n) + 1 + 4 * Eps n * (1 + Real.log n)^2) := by ring
    _ = U c n := by rw [hid]; rfl


lemma hid_lemma (c : ℝ) (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    z3 / (c * sn n)^2 / Vn n = 2 / (c^2 * ell n ^ 2) := by
  have hs := sn_pos hn
  have hV := Vn_pos hn
  have he := ell_pos hn
  have hq := Vn_sq hn
  field_simp
  linear_combination (-2) * hq

lemma nt_eq {n : ℕ} (c : ℝ) : (n:ℝ) * (c * sn n) = 2 * c * Vn n := by
  unfold Vn; ring

lemma lower_F (c : ℝ) (hc : 0 < c) (a : ℝ) (ha : a < 1 / c^2) :
    ∀ᶠ n : ℕ in atTop, a < Sn n (c * sn n) / Vn n := by
  have hz := z3_pos
  set κ := a * c^2 with hκdef
  have hκ : κ < 1 := by
    have : a * c^2 < 1 / c^2 * c^2 := mul_lt_mul_of_pos_right ha (by positivity)
    rwa [one_div, inv_mul_cancel₀ (by positivity)] at this
  set ε := z3 * (1 - max κ 0) / 2 with hε
  have hmax : max κ 0 < 1 := max_lt hκ one_pos
  have hε0 : 0 < ε := by rw [hε]; have : 0 < 1 - max κ 0 := by linarith
                         positivity
  have hεz : ε < z3 := by rw [hε]; have := le_max_right κ 0; nlinarith
  obtain ⟨δ, hδ, hS⟩ := Sn_ge ε hε0
  -- limit of the lower bound
  have hlim : Tendsto (fun n : ℕ => (z3 - ε) / (z3 * c^2) *
      ((Real.log (δ / 2) * (1 / ell n) + Real.log (1 / (c * sn n)) / ell n))^2) atTop
      (𝓝 ((z3 - ε) / (z3 * c^2) * ((Real.log (δ/2) * 0 + 1))^2)) :=
    Tendsto.const_mul _ (((inv_ell.const_mul _).add (log_ratio c hc)).pow 2)
  have hgt : a < (z3 - ε) / (z3 * c^2) * ((Real.log (δ/2) * 0 + 1))^2 := by
    have e : (z3 - ε) / (z3 * c^2) * ((Real.log (δ/2) * 0 + 1))^2 = (1 + max κ 0) / (2 * c^2) := by
      rw [hε]; field_simp; ring
    rw [e, lt_div_iff₀ (by positivity)]
    have := le_max_left κ 0
    nlinarith
  have hVc : Tendsto (fun n : ℕ => Real.exp (-(c * Vn n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Vn_atTop.const_mul_atTop hc)
  filter_upwards [hlim.eventually (lt_mem_nhds hgt), eventually_ge_atTop 3,
    sn_zero.eventually (gt_mem_nhds (show (0:ℝ) < δ / (2 * c) by positivity)),
    Vn_atTop.eventually (eventually_ge_atTop (δ / (2 * c))),
    (logn_V.eventually (gt_mem_nhds (show (0:ℝ) < c / 2 by positivity))),
    hVc.eventually (gt_mem_nhds (show (0:ℝ) < δ / Real.exp δ by positivity)),
    Vn_atTop.eventually (eventually_ge_atTop (Real.log 2 * 2 / c)),
    ((((inv_ell.const_mul (Real.log (δ / 2))).add (log_ratio c hc)) : Tendsto (fun n : ℕ => Real.log (δ / 2) * (1 / ell n) + Real.log (1 / (c * sn n)) / ell n) atTop (𝓝 (Real.log (δ/2) * 0 + 1))).eventually (lt_mem_nhds (show (0:ℝ) < Real.log (δ/2) * 0 + 1 by simp)))]
    with n hlow hn hsn hVδ hlogV hexpV hV2 hrl0'
  have hn2 : 2 ≤ n := by omega
  have he := ell_pos hn2
  have hs := sn_pos hn2
  have hV := Vn_pos hn2
  set t := c * sn n with ht
  have ht0 : 0 < t := by positivity
  have htδ : t < δ / 2 := by
    have := mul_lt_mul_of_pos_left hsn hc
    rw [ht]
    calc c * sn n < c * (δ / (2 * c)) := this
      _ = δ / 2 := by field_simp
  have hnt : (n:ℝ) * t = 2 * c * Vn n := nt_eq c
  -- N
  set N := ⌊δ / t⌋₊ with hN
  have hδt : 2 ≤ δ / t := by rw [le_div_iff₀ ht0]; linarith
  have hNt : (N:ℝ) * t ≤ δ := by
    have : (N:ℝ) ≤ δ / t := Nat.floor_le (by positivity)
    rwa [le_div_iff₀ ht0] at this
  have hNn : N ≤ n := by
    have h1 : (N:ℝ) ≤ n := by
      have : (N:ℝ) ≤ δ / t := Nat.floor_le (by positivity)
      refine this.trans ?_
      rw [div_le_iff₀ ht0, hnt]
      have := mul_le_mul_of_nonneg_left hVδ (by positivity : (0:ℝ) ≤ 2 * c)
      have e : 2 * c * (δ / (2 * c)) = δ := by field_simp
      linarith
    exact_mod_cast h1
  have hN1 : δ / (2 * t) ≤ (N:ℝ) := by
    have := Nat.lt_floor_add_one (δ / t)
    rw [← hN] at this
    have e : δ / (2 * t) = δ / t / 2 := by field_simp
    rw [e]; linarith
  have hNpos : 0 < N := by
    have : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN1
    exact_mod_cast this
  have hC : ((n:ℝ) + 1) * Real.exp δ * Real.exp (-((n:ℝ) * t)) ≤ δ := by
    have h1 : ((n:ℝ) + 1) ≤ Real.exp (c * Vn n) := by
      have hlogn : Real.log n ≤ c / 2 * Vn n := by
        have := mul_lt_mul_of_pos_right hlogV hV
        rw [div_mul_cancel₀ _ hV.ne'] at this; linarith
      have hl2 : Real.log 2 ≤ c / 2 * Vn n := by
        have := mul_le_mul_of_nonneg_left hV2 (by positivity : (0:ℝ) ≤ c / 2)
        have e : c / 2 * (Real.log 2 * 2 / c) = Real.log 2 := by field_simp
        linarith
      have hn0 : (0:ℝ) < n := by positivity
      have : (n:ℝ) + 1 ≤ 2 * n := by
        have : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        linarith
      refine this.trans ?_
      rw [← Real.exp_log (show (0:ℝ) < 2 * n by positivity), Real.log_mul (by norm_num) hn0.ne']
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-((n:ℝ) * t)) = Real.exp (-(c * Vn n)) * Real.exp (-(c * Vn n)) := by
      rw [← Real.exp_add, hnt]; congr 1; ring
    calc ((n:ℝ) + 1) * Real.exp δ * Real.exp (-((n:ℝ) * t))
        ≤ Real.exp (c * Vn n) * Real.exp δ * (Real.exp (-(c * Vn n)) * Real.exp (-(c * Vn n))) := by
          rw [h2]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (by positivity)
      _ = Real.exp δ * Real.exp (-(c * Vn n)) := by
          have : Real.exp (c * Vn n) * Real.exp (-(c * Vn n)) = 1 := by rw [← Real.exp_add]; simp
          calc _ = Real.exp δ * (Real.exp (c * Vn n) * Real.exp (-(c * Vn n))) * Real.exp (-(c * Vn n)) := by ring
            _ = _ := by rw [this]; ring
      _ ≤ δ := by
          have := (lt_div_iff₀ (Real.exp_pos δ)).1 hexpV
          nlinarith
  have hS' := hS n N t ht0 hNn hNt hC
  have hD := (D_bounds N hNpos).1
  have hz' : 0 ≤ z3 - ε := by linarith
  have h3 : (z3 - ε) / t^2 * ((Real.log N)^2 / 2) ≤ Sn n t :=
    le_trans (mul_le_mul_of_nonneg_left hD (by positivity)) hS'
  -- lower bound on log N
  set rl := Real.log (δ / 2) * (1 / ell n) + Real.log (1 / (c * sn n)) / ell n with hrl
  have hr : rl * ell n ≤ Real.log N := by
    have : Real.log (δ / (2 * t)) ≤ Real.log N := Real.log_le_log (by positivity) hN1
    have e : Real.log (δ / (2 * t)) = Real.log (δ / 2) + Real.log (1 / t) := by
      rw [show δ / (2 * t) = δ / 2 * (1 / t) by field_simp, Real.log_mul (by positivity) (by positivity)]
    have e2 : rl * ell n = Real.log (δ / 2) + Real.log (1 / t) := by
      rw [hrl, ht]; field_simp
    linarith
  have hrl0 : 0 ≤ rl := hrl0'.le
  have hr2 : rl ≤ Real.log N / ell n := by rw [le_div_iff₀ he]; exact hr
  have hr3 : rl^2 ≤ (Real.log N / ell n)^2 := pow_le_pow_left₀ hrl0 hr2 2
  have hid := hid_lemma c hc hn2
  have e3 : (z3 - ε) / t^2 * ((Real.log N)^2 / 2) / Vn n = (z3 - ε) / (z3 * c^2) * (Real.log N / ell n)^2 := by
    have : (z3 - ε) / t^2 * ((Real.log N)^2 / 2) / Vn n = (z3 - ε) / z3 * (z3 / t^2 / Vn n) * ((Real.log N)^2 / 2) := by
      field_simp
    rw [this, ht, hid]
    field_simp
  rw [lt_div_iff₀ hV]
  have h4 : (z3 - ε) / (z3 * c^2) * rl^2 ≤ (z3 - ε) / (z3 * c^2) * (Real.log N / ell n)^2 :=
    mul_le_mul_of_nonneg_left hr3 (by positivity)
  have h5 : a < (z3 - ε) / t^2 * ((Real.log N)^2 / 2) / Vn n := by
    rw [e3]; exact lt_of_lt_of_le hlow h4
  have h6 := (lt_div_iff₀ hV).1 h5
  exact lt_of_lt_of_le h6 h3


lemma F_limit (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => Sn n (c * sn n) / Vn n) atTop (𝓝 (1 / c^2)) := by
  rw [tendsto_order]
  refine ⟨fun a ha => lower_F c hc a ha, fun a ha => ?_⟩
  filter_upwards [upper_F c hc, (U_tendsto c hc).eventually (gt_mem_nhds ha)] with n h1 h2
  exact lt_of_le_of_lt h1 h2

/-! ### polynomials -/

section poly
open Polynomial

noncomputable def wt (m : ℕ) : ℕ := m * OMA.S_oeis_a318413.tau3 m

lemma wt_one : wt 1 = 1 := by
  unfold wt OMA.S_oeis_a318413.tau3
  simp

noncomputable def G (n m : ℕ) : ℕ[X] := ∑ j ∈ range (n / m + 1), X ^ (m * j)
noncomputable def Pn (n : ℕ) : ℕ[X] := ∏ m ∈ Icc 1 n, G n m ^ wt m
noncomputable def Qn (n : ℕ) : ℕ[X] := ∏ m ∈ Icc 1 n, G n m ^ (wt m - if m = 1 then 1 else 0)

lemma Pn_eq (n : ℕ) (hn : 1 ≤ n) : Pn n = Qn n * G n 1 := by
  unfold Pn Qn
  have h1 : ∀ m ∈ Icc 1 n, G n m ^ wt m = G n m ^ (wt m - if m = 1 then 1 else 0) * (if m = 1 then G n m else 1) := by
    intro m _
    by_cases hm : m = 1
    · subst hm; rw [if_pos rfl, if_pos rfl, wt_one]; simp
    · rw [if_neg hm, if_neg hm]; simp
  rw [prod_congr rfl h1, prod_mul_distrib, prod_ite_eq', if_pos (mem_Icc.2 ⟨le_rfl, hn⟩)]

lemma G1_coeff (n k : ℕ) (hk : k ≤ n) : (G n 1).coeff k = 1 := by
  unfold G
  simp only [Nat.div_one, one_mul, finset_sum_coeff, coeff_X_pow]
  rw [sum_ite_eq]
  simp [Nat.lt_succ_iff, hk]

lemma coeff_le (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n) : (Qn n).coeff m ≤ (Pn n).coeff n := by
  rw [Pn_eq n hn, Polynomial.coeff_mul]
  have hmem : (m, n - m) ∈ antidiagonal n := by rw [HasAntidiagonal.mem_antidiagonal]; simp only; omega
  have := single_le_sum (f := fun x : ℕ × ℕ => (Qn n).coeff x.1 * (G n 1).coeff x.2) (fun _ _ => Nat.zero_le _) hmem
  refine le_trans ?_ this
  simp only
  rw [G1_coeff n (n - m) (by omega), mul_one]

noncomputable def evH (x : ℝ) : ℕ[X] →+* ℝ :=
  (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (Nat.castRingHom ℝ))

noncomputable def ev (P : ℕ[X]) (t : ℝ) : ℝ := evH (Real.exp (-t)) P

lemma ev_sum (P : ℕ[X]) (t : ℝ) :
    ev P t = ∑ m ∈ range (P.natDegree + 1), (P.coeff m : ℝ) * Real.exp (-(m * t)) := by
  unfold ev evH
  simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom]
  rw [eval_map, eval₂_eq_sum_range]
  refine sum_congr rfl fun m _ => ?_
  rw [← Real.exp_nat_mul]
  simp only [eq_natCast]
  congr 2; ring

lemma ev_G (n m : ℕ) (t : ℝ) : ev (G n m) t = ∑ j ∈ range (n / m + 1), Real.exp (-t) ^ (m * j) := by
  unfold ev G
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [evH]

lemma ev_pos_of (P : ℕ[X]) (t : ℝ) : 0 ≤ ev P t := by
  rw [ev_sum]; exact sum_nonneg fun _ _ => by positivity



lemma G_val (n m : ℕ) (t : ℝ) (hm : 1 ≤ m) (ht : 0 < t) :
    ev (G n m) t * (1 - Real.exp (-((m:ℝ) * t))) = 1 - Real.exp (-((m * (n / m + 1) : ℕ) * t)) := by
  rw [ev_G]
  have : ∀ j : ℕ, Real.exp (-t) ^ (m * j) = (Real.exp (-((m:ℝ) * t))) ^ j := by
    intro j
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  simp only [this]
  rw [mul_comm, mul_neg_geom_sum, ← Real.exp_nat_mul]
  congr 2; push_cast; ring

lemma G_log (n m : ℕ) (t : ℝ) (hm : 1 ≤ m) (hmn : m ≤ n) (ht : 0 < t) :
    phi (m * t) + Real.log (1 - Real.exp (-((n:ℝ) * t))) ≤ Real.log (ev (G n m) t) ∧
    Real.log (ev (G n m) t) ≤ phi (m * t) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hρ0 : 0 < 1 - Real.exp (-((m:ℝ) * t)) := by
    have : Real.exp (-((m:ℝ) * t)) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith)
    linarith
  have hv := G_val n m t hm ht
  set ρ := 1 - Real.exp (-((m:ℝ) * t)) with hρ
  have hexpN : Real.exp (-((m * (n / m + 1) : ℕ) * t)) ≤ Real.exp (-((n:ℝ) * t)) := by
    apply Real.exp_le_exp.2
    have h1 : n < m * (n / m + 1) := by
      have := Nat.lt_div_mul_add (a := n) (b := m) (by omega)
      rw [mul_add, mul_comm]; omega
    have h2 : (n:ℝ) ≤ ((m * (n / m + 1) : ℕ) : ℝ) := by exact_mod_cast h1.le
    nlinarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdn : 0 < 1 - Real.exp (-((n:ℝ) * t)) := by
    have : Real.exp (-((n:ℝ) * t)) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith)
    linarith
  have hge : ev (G n m) t = (1 - Real.exp (-((m * (n / m + 1) : ℕ) * t))) / ρ := by
    rw [eq_div_iff hρ0.ne']; exact hv
  have hpos : 0 < 1 - Real.exp (-((m * (n / m + 1) : ℕ) * t)) := by
    have := lt_of_lt_of_le hdn (by linarith : 1 - Real.exp (-((n:ℝ) * t)) ≤ 1 - Real.exp (-((m * (n / m + 1) : ℕ) * t)))
    exact this
  have hphi : phi (m * t) = -Real.log ρ := by unfold phi; rfl
  rw [hphi, hge]
  constructor
  · rw [Real.log_div hpos.ne' hρ0.ne']
    have : Real.log (1 - Real.exp (-((n:ℝ) * t))) ≤ Real.log (1 - Real.exp (-((m * (n / m + 1) : ℕ) * t))) :=
      Real.log_le_log hdn (by linarith)
    linarith
  · rw [Real.log_div hpos.ne' hρ0.ne']
    have : Real.log (1 - Real.exp (-((m * (n / m + 1) : ℕ) * t))) ≤ 0 :=
      Real.log_nonpos hpos.le (by linarith [Real.exp_pos (-((m * (n / m + 1) : ℕ) * t))])
    linarith

lemma ev_G_pos (n m : ℕ) (t : ℝ) : 0 < ev (G n m) t := by
  rw [ev_G, sum_range_succ']
  have : 0 ≤ ∑ j ∈ range (n / m), Real.exp (-t) ^ (m * (j + 1)) := sum_nonneg fun _ _ => by positivity
  simp only [mul_zero, pow_zero]
  linarith

lemma log_ev_Pn (n : ℕ) (t : ℝ) : Real.log (ev (Pn n) t) = ∑ m ∈ Icc 1 n, (wt m : ℝ) * Real.log (ev (G n m) t) := by
  unfold Pn ev
  rw [map_prod]
  rw [Real.log_prod (fun m _ => by
    rw [map_pow]; exact (pow_pos (by have := ev_G_pos n m t; unfold ev at this; exact this) _).ne')]
  refine sum_congr rfl fun m _ => ?_
  rw [map_pow, Real.log_pow]

lemma wt_le (m : ℕ) : wt m ≤ m ^ 3 := by
  unfold wt OMA.S_oeis_a318413.tau3
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : ∑ d ∈ Nat.divisors m, (Nat.divisors d).card ≤ m ^ 2 := by
      calc ∑ d ∈ Nat.divisors m, (Nat.divisors d).card ≤ ∑ d ∈ Nat.divisors m, m :=
            sum_le_sum fun d hd => (Nat.card_divisors_le_self d).trans (Nat.divisor_le hd)
        _ = (Nat.divisors m).card * m := by simp
        _ ≤ m * m := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self m)
        _ = m ^ 2 := by ring
    calc m * ∑ d ∈ Nat.divisors m, (Nat.divisors d).card ≤ m * m ^ 2 := Nat.mul_le_mul_left _ this
      _ = m ^ 3 := by ring

lemma wt_sum_le (n : ℕ) : ∑ m ∈ Icc 1 n, (wt m : ℝ) ≤ (n:ℝ) ^ 4 := by
  have h : ∑ m ∈ Icc 1 n, wt m ≤ n ^ 4 := by
    calc ∑ m ∈ Icc 1 n, wt m ≤ ∑ m ∈ Icc 1 n, n ^ 3 :=
          sum_le_sum fun m hm => (wt_le m).trans (Nat.pow_le_pow_left (mem_Icc.1 hm).2 3)
      _ = n * n ^ 3 := by simp
      _ = n ^ 4 := by ring
  exact_mod_cast h


lemma Lam_upper (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 < t) : Real.log (ev (Pn n) t) ≤ Sn n t := by
  rw [log_ev_Pn]
  unfold Sn
  refine sum_le_sum fun m hm => ?_
  have h1 := (mem_Icc.1 hm).1
  have h2 := (mem_Icc.1 hm).2
  have := (G_log n m t h1 h2 ht).2
  unfold wt
  push_cast
  exact mul_le_mul_of_nonneg_left this (by positivity)

lemma log_one_sub_ge (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1/2) : -2 * x ≤ Real.log (1 - x) := by
  have hp : 0 < 1 - x := by linarith
  have := Real.one_sub_inv_le_log_of_pos hp
  have h2 : -2 * x ≤ 1 - (1 - x)⁻¹ := by
    have e : 1 - (1 - x)⁻¹ = -x / (1 - x) := by field_simp; ring
    rw [e, le_div_iff₀ hp]
    nlinarith
  linarith

lemma Lam_lower (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 < t) (hx : Real.exp (-((n:ℝ) * t)) ≤ 1/2) :
    Sn n t - 2 * (n:ℝ)^4 * Real.exp (-((n:ℝ) * t)) ≤ Real.log (ev (Pn n) t) := by
  rw [log_ev_Pn]
  set x := Real.exp (-((n:ℝ) * t)) with hx0
  have hxp : 0 ≤ x := (Real.exp_pos _).le
  have hlog := log_one_sub_ge x hxp hx
  have hlog0 : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have h1 : ∑ m ∈ Icc 1 n, (wt m : ℝ) * (phi (m * t) + Real.log (1 - x)) ≤
      ∑ m ∈ Icc 1 n, (wt m : ℝ) * Real.log (ev (G n m) t) := by
    refine sum_le_sum fun m hm => ?_
    have := (G_log n m t (mem_Icc.1 hm).1 (mem_Icc.1 hm).2 ht).1
    exact mul_le_mul_of_nonneg_left this (by positivity)
  refine le_trans ?_ h1
  have e : ∑ m ∈ Icc 1 n, (wt m : ℝ) * (phi (m * t) + Real.log (1 - x)) =
      Sn n t + (∑ m ∈ Icc 1 n, (wt m : ℝ)) * Real.log (1 - x) := by
    unfold Sn
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    unfold wt; push_cast; ring
  rw [e]
  have h2 : (n:ℝ)^4 * Real.log (1 - x) ≤ (∑ m ∈ Icc 1 n, (wt m : ℝ)) * Real.log (1 - x) :=
    mul_le_mul_of_nonpos_right (wt_sum_le n) hlog0
  have h3 : (n:ℝ)^4 * (-2 * x) ≤ (n:ℝ)^4 * Real.log (1 - x) := mul_le_mul_of_nonneg_left hlog (by positivity)
  nlinarith

lemma ev_G_ge_one (n m : ℕ) (t : ℝ) : 1 ≤ ev (G n m) t := by
  rw [ev_G, sum_range_succ']
  have : 0 ≤ ∑ j ∈ range (n / m), Real.exp (-t) ^ (m * (j + 1)) := sum_nonneg fun _ _ => by positivity
  simp only [mul_zero, pow_zero]
  linarith

lemma log_evR_le (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 < t) : Real.log (ev (G n 1) t) ≤ Real.log (1 + 1 / t) := by
  have h := (G_log n 1 t le_rfl hn ht).2
  refine h.trans ?_
  unfold phi
  have h1 : 0 < 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    linarith
  have h2 : t / (1 + t) ≤ 1 - Real.exp (-(((1:ℕ):ℝ) * t)) := by
    simp only [Nat.cast_one, one_mul]
    have := Real.add_one_le_exp t
    have e : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
    rw [e]
    have hp := Real.exp_pos t
    rw [div_le_iff₀ (by linarith)]
    have : (Real.exp t)⁻¹ * Real.exp t = 1 := inv_mul_cancel₀ hp.ne'
    nlinarith [inv_pos.2 hp]
  have h3 : 0 < t / (1 + t) := by positivity
  have := Real.log_le_log h3 h2
  have e : Real.log (1 + 1 / t) = - Real.log (t / (1 + t)) := by
    rw [← Real.log_inv]; congr 1; field_simp; ring
  rw [e]
  simp only [Nat.cast_one, one_mul] at this ⊢
  linarith


lemma ev_Qn_pos (n : ℕ) (t : ℝ) : 0 < ev (Qn n) t := by
  unfold Qn ev
  rw [map_prod]
  exact prod_pos fun m _ => by
    rw [map_pow]; exact pow_pos (by have := ev_G_pos n m t; unfold ev at this; exact this) _

lemma ev_Pn_pos (n : ℕ) (t : ℝ) : 0 < ev (Pn n) t := by
  unfold Pn ev
  rw [map_prod]
  exact prod_pos fun m _ => by
    rw [map_pow]; exact pow_pos (by have := ev_G_pos n m t; unfold ev at this; exact this) _

lemma ev_mul (P Q : ℕ[X]) (t : ℝ) : ev (P * Q) t = ev P t * ev Q t := by
  unfold ev; rw [map_mul]

lemma Qn_coeff_zero (n : ℕ) : (Qn n).coeff 0 = 1 := by
  unfold Qn
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_prod]
  refine prod_eq_one fun m hm => ?_
  rw [eval_pow]
  have : (G n m).eval 0 = 1 := by
    unfold G
    rw [eval_finset_sum, sum_range_succ']
    have h1 : 1 ≤ m := (mem_Icc.1 hm).1
    simp only [mul_zero, pow_zero, eval_pow, eval_X, eval_one]
    have : ∑ j ∈ range (n / m), (0:ℕ) ^ (m * (j + 1)) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      exact zero_pow (by positivity)
    rw [this]; simp
  rw [this, one_pow]

lemma an_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ (Pn n).coeff n := by
  have := coeff_le n 0 hn (by omega)
  rw [Qn_coeff_zero] at this
  exact this

lemma a_upper (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    Real.log ((Pn n).coeff n) ≤ Real.log (ev (Pn n) t) + n * t := by
  have h1 : ((Pn n).coeff n : ℝ) * Real.exp (-(n * t)) ≤ ev (Pn n) t := by
    rw [ev_sum]
    by_cases hmem : n ∈ range ((Pn n).natDegree + 1)
    · exact single_le_sum (f := fun m : ℕ => ((Pn n).coeff m : ℝ) * Real.exp (-(m * t)))
        (fun _ _ => by positivity) hmem
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hmem)]
      simp only [Nat.cast_zero, zero_mul]
      exact sum_nonneg fun _ _ => by positivity
  have ha : (0:ℝ) < (Pn n).coeff n := by exact_mod_cast an_pos n hn
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
  linarith

lemma split (n : ℕ) (hn : 1 ≤ n) (T T1 T2 M : ℝ) (h1 : T1 ≤ T) (h2 : T ≤ T2) (hT : 0 ≤ T) :
    ev (Qn n) T ≤ Real.exp (-((T - T1) * n)) * ev (Qn n) T1 + Real.exp ((T2 - T) * M) * ev (Qn n) T2
      + (n+1) * ((Pn n).coeff n : ℝ) * Real.exp (-(M * T)) := by
  set b : ℕ → ℝ := fun m => ((Qn n).coeff m : ℝ) with hb
  have hb0 : ∀ m, 0 ≤ b m := fun m => by rw [hb]; positivity
  have hterm : ∀ m : ℕ, b m * Real.exp (-(m * T)) ≤
      Real.exp (-((T - T1) * n)) * (b m * Real.exp (-(m * T1))) +
      Real.exp ((T2 - T) * M) * (b m * Real.exp (-(m * T2))) +
      (if m ≤ n then ((Pn n).coeff n : ℝ) * Real.exp (-(M * T)) else 0) := by
    intro m
    have p1 : 0 ≤ Real.exp (-((T - T1) * n)) * (b m * Real.exp (-(m * T1))) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (hb0 m) (Real.exp_pos _).le)
    have p2 : 0 ≤ Real.exp ((T2 - T) * M) * (b m * Real.exp (-(m * T2))) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (hb0 m) (Real.exp_pos _).le)
    by_cases hm : m ≤ n
    · rw [if_pos hm]
      have p3 : (0:ℝ) ≤ ((Pn n).coeff n : ℝ) * Real.exp (-(M * T)) := by positivity
      by_cases hM : (m:ℝ) ≤ M
      · have : b m * Real.exp (-(m * T)) ≤ Real.exp ((T2 - T) * M) * (b m * Real.exp (-(m * T2))) := by
          rw [mul_left_comm, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hb0 m)
          nlinarith
        linarith
      · have : b m * Real.exp (-(m * T)) ≤ ((Pn n).coeff n : ℝ) * Real.exp (-(M * T)) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
          · rw [hb]; simp only; exact_mod_cast coeff_le n m hn hm
          · have := mul_le_mul_of_nonneg_right (not_le.1 hM).le hT
            linarith
        linarith
    · rw [if_neg hm, add_zero]
      have hmn : (n:ℝ) ≤ m := by exact_mod_cast (by omega : n ≤ m)
      have : b m * Real.exp (-(m * T)) ≤ Real.exp (-((T - T1) * n)) * (b m * Real.exp (-(m * T1))) := by
        rw [mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hb0 m)
        nlinarith
      linarith
  rw [ev_sum, ev_sum, ev_sum]
  refine (sum_le_sum fun m _ => hterm m).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  refine add_le_add le_rfl ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : ((range ((Qn n).natDegree + 1)).filter (fun m => m ≤ n)).card ≤ n + 1 := by
    rw [← card_range (n+1)]
    refine card_le_card fun m hm => ?_
    have := (mem_filter.1 hm).2
    exact mem_range.2 (by omega)
  exact_mod_cast this

end poly

open Polynomial in
lemma Pn_ev (n : ℕ) (hn : 1 ≤ n) (t : ℝ) : ev (Pn n) t = ev (Qn n) t * ev (G n 1) t := by
  rw [Pn_eq n hn, ev_mul]

lemma inv_V : Tendsto (fun n : ℕ => 1 / Vn n) atTop (𝓝 0) := Vn_atTop.const_div_atTop 1

lemma exp_one_le_half : Real.exp (-1) ≤ 1/2 := by
  have h := Real.add_one_le_exp (1:ℝ)
  rw [Real.exp_neg]
  have hp := Real.exp_pos 1
  rw [inv_eq_one_div, div_le_div_iff₀ hp (by norm_num)]
  linarith

lemma conv_Q (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log (ev (Qn n) (c * sn n)) / Vn n) atTop (𝓝 (1 / c^2)) := by
  have hF := F_limit c hc
  have hVc : Tendsto (fun n : ℕ => Real.exp (-(c * Vn n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Vn_atTop.const_mul_atTop hc)
  have hb : Tendsto (fun n : ℕ => Real.log 2 * (1 / Vn n) + Real.log n / Vn n) atTop (𝓝 (Real.log 2 * 0 + 0)) :=
    (inv_V.const_mul _).add logn_V
  rw [mul_zero, add_zero] at hb
  have hlow : Tendsto (fun n : ℕ => Sn n (c * sn n) / Vn n - 2 * Real.exp (-(c * Vn n)) -
      (Real.log 2 * (1 / Vn n) + Real.log n / Vn n)) atTop (𝓝 (1 / c^2 - 2 * 0 - 0)) :=
    (hF.sub (hVc.const_mul 2)).sub hb
  rw [mul_zero, sub_zero, sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hF ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, logn_V.eventually (gt_mem_nhds (show (0:ℝ) < c / 4 by positivity)),
      Vn_atTop.eventually (eventually_ge_atTop (1 / (2 * c))), Vn_atTop.eventually (eventually_ge_atTop 1)] with n hn h1 h2 h3
    have hn1 : 1 ≤ n := by omega
    have hV := Vn_pos hn
    have hs := sn_pos hn
    set t := c * sn n with ht
    have ht0 : 0 < t := by positivity
    have hnt : (n:ℝ) * t = 2 * c * Vn n := nt_eq c
    have hnt1 : 1 ≤ (n:ℝ) * t := by
      rw [hnt]
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2 * c)
      have e : 2 * c * (1 / (2 * c)) = 1 := by field_simp
      linarith
    have hx : Real.exp (-((n:ℝ) * t)) ≤ 1 / 2 := by
      refine le_trans ?_ exp_one_le_half
      exact Real.exp_le_exp.2 (by linarith)
    have hL := Lam_lower n hn1 t ht0 hx
    have hR := log_evR_le n hn1 t ht0
    have hPe := Pn_ev n hn1 t
    have hQ := ev_Qn_pos n t
    have hRp := ev_G_pos n 1 t
    have hlogQ : Real.log (ev (Qn n) t) = Real.log (ev (Pn n) t) - Real.log (ev (G n 1) t) := by
      rw [hPe, Real.log_mul hQ.ne' hRp.ne']; ring
    have hlogn : 4 * Real.log n ≤ c * Vn n := by
      have := mul_lt_mul_of_pos_right h1 hV
      rw [div_mul_cancel₀ _ hV.ne'] at this; linarith
    have hn0 : (0:ℝ) < n := by positivity
    have hpow : (n:ℝ)^4 * Real.exp (-((n:ℝ) * t)) ≤ Real.exp (-(c * Vn n)) := by
      have e1 : (n:ℝ)^4 = Real.exp (4 * Real.log n) := by
        rw [show (4:ℝ) * Real.log n = Real.log ((n:ℝ)^4) by rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
      rw [e1, ← Real.exp_add]
      apply Real.exp_le_exp.2
      rw [hnt]; linarith
    have h1t : 1 / t ≤ n := by rw [div_le_iff₀ ht0]; linarith
    have hlogR : Real.log (1 + 1 / t) ≤ Real.log 2 + Real.log n := by
      rw [← Real.log_mul (by norm_num) hn0.ne']
      apply Real.log_le_log (by positivity)
      have : (1:ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith
    have hE0 := (Real.exp_pos (-(c * Vn n))).le
    have hkey : Sn n t - 2 * Real.exp (-(c * Vn n)) - (Real.log 2 + Real.log n) ≤ Real.log (ev (Qn n) t) := by
      have : 2 * (n:ℝ)^4 * Real.exp (-((n:ℝ) * t)) ≤ 2 * Real.exp (-(c * Vn n)) := by nlinarith
      linarith
    have e : Sn n t / Vn n - 2 * Real.exp (-(c * Vn n)) - (Real.log 2 * (1 / Vn n) + Real.log n / Vn n) =
        (Sn n t - 2 * Real.exp (-(c * Vn n)) * Vn n - (Real.log 2 + Real.log n)) / Vn n := by
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ hV.le
    nlinarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ n := by omega
    have hV := Vn_pos hn
    have hs := sn_pos hn
    set t := c * sn n with ht
    have ht0 : 0 < t := by positivity
    have hL := Lam_upper n hn1 t ht0
    have hPe := Pn_ev n hn1 t
    have hQ := ev_Qn_pos n t
    have hRp := ev_G_pos n 1 t
    have hR1 := ev_G_ge_one n 1 t
    have hlogQ : Real.log (ev (Qn n) t) = Real.log (ev (Pn n) t) - Real.log (ev (G n 1) t) := by
      rw [hPe, Real.log_mul hQ.ne' hRp.ne']; ring
    have : 0 ≤ Real.log (ev (G n 1) t) := Real.log_nonneg hR1
    apply div_le_div_of_nonneg_right _ hV.le
    linarith


lemma third (u y : ℕ → ℝ) (hy : ∀ n, 0 < y n) (hu : ∀ n, 0 < u n) (z : ℝ) (hz : z < 0)
    (h : Tendsto (fun n => (Real.log (u n) - Real.log (y n)) / Vn n) atTop (𝓝 z)) :
    ∀ᶠ n in atTop, u n ≤ y n / 3 := by
  have h1 : Tendsto (fun n => (Real.log (u n) - Real.log (y n)) / Vn n * Vn n) atTop atBot :=
    h.neg_mul_atTop hz Vn_atTop
  filter_upwards [h1.eventually_le_atBot (-Real.log 3), eventually_ge_atTop 2] with n hn h2
  rw [div_mul_cancel₀ _ (Vn_pos h2).ne'] at hn
  have : Real.log (u n) ≤ Real.log (y n / 3) := by
    rw [Real.log_div (hy n).ne' (by norm_num)]; linarith
  exact (Real.log_le_log_iff (hu n) (by have := hy n; positivity)).1 this

lemma lower_main (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (hc : c < 1 / (1 + δ)^2 + 2 / (1 + δ)^4) :
    ∀ᶠ n : ℕ in atTop, c < Real.log ((Pn n).coeff n) / Vn n := by
  have hd : 0 < 1 + δ := by linarith
  have q1 := conv_Q (1 + δ) hd
  have q0 := conv_Q 1 one_pos
  have q2 := conv_Q ((1 + δ)^2) (by positivity)
  have T1 : ∀ᶠ n : ℕ in atTop, Real.exp (-(2 * δ * Vn n)) * ev (Qn n) (1 * sn n) ≤ ev (Qn n) ((1 + δ) * sn n) / 3 := by
    refine third _ _ (fun n => ev_Qn_pos n _) (fun n => mul_pos (Real.exp_pos _) (ev_Qn_pos n _))
      (-(2 * δ) + 1 / 1^2 - 1 / (1 + δ)^2) ?_ ?_
    · have e : -(2 * δ) + 1 / 1^2 - 1 / (1 + δ)^2 = -(δ^2 * (3 + 2 * δ)) / (1 + δ)^2 := by field_simp; ring
      rw [e]; exact div_neg_of_neg_of_pos (by nlinarith [sq_nonneg δ, mul_pos hδ hδ]) (by positivity)
    · refine ((q0.const_add (-(2 * δ))).sub q1).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [Real.log_mul (Real.exp_pos _).ne' (ev_Qn_pos n _).ne', Real.log_exp]
      have := (Vn_pos hn).ne'
      field_simp
  have T2 : ∀ᶠ n : ℕ in atTop, Real.exp (2 * δ / (1 + δ)^4 * Vn n) * ev (Qn n) ((1 + δ)^2 * sn n) ≤
      ev (Qn n) ((1 + δ) * sn n) / 3 := by
    refine third _ _ (fun n => ev_Qn_pos n _) (fun n => mul_pos (Real.exp_pos _) (ev_Qn_pos n _))
      (2 * δ / (1 + δ)^4 + 1 / ((1 + δ)^2)^2 - 1 / (1 + δ)^2) ?_ ?_
    · have e : 2 * δ / (1 + δ)^4 + 1 / ((1 + δ)^2)^2 - 1 / (1 + δ)^2 = -(δ^2) / (1 + δ)^4 := by field_simp; ring
      rw [e]; exact div_neg_of_neg_of_pos (by nlinarith [mul_pos hδ hδ]) (by positivity)
    · refine ((q2.const_add (2 * δ / (1 + δ)^4)).sub q1).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [Real.log_mul (Real.exp_pos _).ne' (ev_Qn_pos n _).ne', Real.log_exp]
      have := (Vn_pos hn).ne'
      field_simp
  have hlogV : Tendsto (fun n : ℕ => 3 * (Real.log n / Vn n)) atTop (𝓝 (3 * 0)) := logn_V.const_mul 3
  have hlow : Tendsto (fun n : ℕ => Real.log (ev (Qn n) ((1 + δ) * sn n)) / Vn n + 2 / (1 + δ)^4 - 3 * (Real.log n / Vn n)) atTop
      (𝓝 (1 / (1 + δ)^2 + 2 / (1 + δ)^4)) := by
    have := (q1.add_const (2 / (1 + δ)^4)).sub hlogV
    rwa [mul_zero, sub_zero] at this
  filter_upwards [T1, T2, hlow.eventually (lt_mem_nhds hc), eventually_ge_atTop 3] with n h1 h2 h3 hn
  have hn2 : 2 ≤ n := by omega
  have hV := Vn_pos hn2
  have hs := sn_pos hn2
  have hn0 : (0:ℝ) < n := by positivity
  have hnt : (n:ℝ) * sn n = 2 * Vn n := by have := nt_eq (n := n) 1; simpa using this
  refine h3.trans_le ?_
  have hs1 := split n (by omega) ((1 + δ) * sn n) (1 * sn n) ((1 + δ)^2 * sn n) (n / (1 + δ)^5)
    (by nlinarith [mul_pos hδ hs]) (by nlinarith [mul_pos hδ hs, mul_pos (mul_pos hδ hδ) hs]) (by positivity)
  have e1 : ((1 + δ) * sn n - 1 * sn n) * n = 2 * δ * Vn n := by rw [← mul_comm] at hnt; nlinarith
  have e2 : ((1 + δ)^2 * sn n - (1 + δ) * sn n) * (n / (1 + δ)^5) = 2 * δ / (1 + δ)^4 * Vn n := by
    have : (sn n) * n = 2 * Vn n := by linarith
    field_simp
    nlinarith [this]
  have e3 : n / (1 + δ)^5 * ((1 + δ) * sn n) = 2 / (1 + δ)^4 * Vn n := by
    have : (sn n) * n = 2 * Vn n := by linarith
    field_simp
    nlinarith [this]
  rw [e1, e2, e3] at hs1
  have hq := ev_Qn_pos n ((1 + δ) * sn n)
  have hmid : ev (Qn n) ((1 + δ) * sn n) ≤ (3 * (n + 1)) * ((Pn n).coeff n : ℝ) * Real.exp (-(2 / (1 + δ)^4 * Vn n)) := by
    linarith
  have ha : (0:ℝ) < (Pn n).coeff n := by exact_mod_cast an_pos n (by omega)
  have hl := Real.log_le_log hq hmid
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) ha.ne', Real.log_exp] at hl
  have hlog3 : Real.log (3 * ((n:ℝ) + 1)) ≤ 3 * Real.log n := by
    rw [show (3:ℝ) * Real.log n = Real.log ((n:ℝ) ^ 3) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ n - 3) hn0.le, mul_nonneg (by linarith : (0:ℝ) ≤ n - 3) (sq_nonneg (n:ℝ))]
  rw [le_div_iff₀ hV]
  have : (Real.log (ev (Qn n) ((1 + δ) * sn n)) / Vn n + 2 / (1 + δ)^4 - 3 * (Real.log n / Vn n)) * Vn n =
      Real.log (ev (Qn n) ((1 + δ) * sn n)) + 2 / (1 + δ)^4 * Vn n - 3 * Real.log n := by
    field_simp
  rw [this]
  linarith


theorem limit3 : Tendsto (fun n : ℕ => Real.log ((Pn n).coeff n) / Vn n) atTop (𝓝 3) := by
  rw [tendsto_order]
  constructor
  · intro c hc
    have hcont : Tendsto (fun δ : ℝ => 1 / (1 + δ)^2 + 2 / (1 + δ)^4) (𝓝[>] 0) (𝓝 3) := by
      have : ContinuousAt (fun δ : ℝ => 1 / (1 + δ)^2 + 2 / (1 + δ)^4) 0 := by
        refine ContinuousAt.add ?_ ?_
        · exact ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
        · exact ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
      have h : Tendsto (fun δ : ℝ => 1 / (1 + δ)^2 + 2 / (1 + δ)^4) (𝓝 0) (𝓝 (1 / (1 + 0)^2 + 2 / (1 + 0)^4)) :=
        this.tendsto
      rw [show (1:ℝ) / (1 + 0)^2 + 2 / (1 + 0)^4 = 3 by norm_num] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h1, h2⟩ := ((hcont.eventually (lt_mem_nhds hc)).and self_mem_nhdsWithin).exists
    exact lower_main δ h2 c h1
  · intro c hc
    have q := (F_limit 1 one_pos).add_const 2
    norm_num at q
    filter_upwards [q.eventually (gt_mem_nhds hc), eventually_ge_atTop 2] with n h1 hn
    refine lt_of_le_of_lt ?_ h1
    have hV := Vn_pos hn
    have hs := sn_pos hn
    have h := a_upper n (by omega) (1 * sn n)
    have h2 := Lam_upper n (by omega) (1 * sn n) (by positivity)
    have hnt : (n:ℝ) * (1 * sn n) = 2 * 1 * Vn n := nt_eq 1
    simp only [one_mul] at h h2 hnt
    rw [div_le_iff₀ hV, add_mul, div_mul_cancel₀ _ hV.ne']
    linarith

/-! ### passing to the power series statement -/

open PowerSeries in
lemma coeff_congr (n : ℕ) (S : Finset ℕ) (F G : ℕ → ℚ⟦X⟧) (h : ∀ m ∈ S, (X : ℚ⟦X⟧) ^ (n+1) ∣ F m - G m) :
    coeff n (∏ m ∈ S, F m) = coeff n (∏ m ∈ S, G m) := by
  let I := Ideal.span {(X : ℚ⟦X⟧) ^ (n+1)}
  let ψ := Ideal.Quotient.mk I
  have h1 : ψ (∏ m ∈ S, F m) = ψ (∏ m ∈ S, G m) := by
    rw [map_prod, map_prod]
    exact prod_congr rfl fun m hm => by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact h m hm
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h1
  have := h1 n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at this

open PowerSeries in
lemma geo_trunc (n m : ℕ) (hm : 1 ≤ m) : (X : ℚ⟦X⟧) ^ (n+1) ∣
    (1 - (X : ℚ⟦X⟧) ^ m)⁻¹ - ∑ j ∈ range (n / m + 1), (X : ℚ⟦X⟧) ^ (m * j) := by
  have hinv : (1 - (X : ℚ⟦X⟧) ^ m)⁻¹ * (1 - X ^ m) = 1 := PowerSeries.inv_mul_cancel _ (by simp [zero_pow (show m ≠ 0 by omega)])
  have hgeo : (1 - (X : ℚ⟦X⟧) ^ m) * ∑ j ∈ range (n / m + 1), (X : ℚ⟦X⟧) ^ (m * j) = 1 - X ^ (m * (n / m + 1)) := by
    have := mul_neg_geom_sum ((X : ℚ⟦X⟧) ^ m) (n / m + 1)
    simp only [← pow_mul] at this
    exact this
  have e : (1 - (X : ℚ⟦X⟧) ^ m)⁻¹ - ∑ j ∈ range (n / m + 1), (X : ℚ⟦X⟧) ^ (m * j) =
      (1 - (X : ℚ⟦X⟧) ^ m)⁻¹ * X ^ (m * (n / m + 1)) := by
    linear_combination (∑ j ∈ range (n / m + 1), (X : ℚ⟦X⟧) ^ (m * j)) * hinv - (1 - (X : ℚ⟦X⟧) ^ m)⁻¹ * hgeo
  rw [e]
  refine Dvd.dvd.mul_left (pow_dvd_pow _ ?_) _
  have := Nat.lt_div_mul_add (a := n) (b := m) (by omega)
  rw [mul_add, mul_comm]; omega

open PowerSeries in
lemma coeff_link (n : ℕ) :
    (((Pn n).coeff n : ℕ) : ℚ) = PowerSeries.coeff n
      (∏ m ∈ Icc 1 n, ((1 - (X : PowerSeries ℚ) ^ m)⁻¹) ^ (m * OMA.S_oeis_a318413.tau3 m)) := by
  let ψ : Polynomial ℕ →+* PowerSeries ℚ :=
    (Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.mapRingHom (Nat.castRingHom ℚ))
  have h0 : (((Pn n).coeff n : ℕ) : ℚ) = PowerSeries.coeff n (ψ (Pn n)) := by
    simp only [ψ, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeff_coe, Polynomial.coeff_map, eq_natCast]
  have hX : ψ Polynomial.X = PowerSeries.X := by simp [ψ]
  rw [h0]
  have hprod : ψ (Pn n) = ∏ m ∈ Icc 1 n, (ψ (G n m)) ^ (m * OMA.S_oeis_a318413.tau3 m) := by
    unfold Pn
    rw [map_prod]
    refine prod_congr rfl fun m _ => ?_
    rw [map_pow]; rfl
  rw [hprod]
  symm
  refine coeff_congr n _ _ _ fun m hm => ?_
  have hm1 := (mem_Icc.1 hm).1
  have hG : ψ (G n m) = ∑ j ∈ range (n / m + 1), (X : PowerSeries ℚ) ^ (m * j) := by
    unfold G
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_pow, hX]
  rw [hG]
  exact (geo_trunc n m hm1).trans (sub_dvd_pow_sub_pow _ _ _)


lemma zeta_eq : (riemannZeta 3).re = z3 := by
  have h : riemannZeta 3 = (z3 : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num)]
    unfold z3
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun l => ?_
    have : ((l:ℂ) + 1) ^ (3:ℂ) = ((l:ℂ) + 1) ^ (3:ℕ) := by
      rw [← Complex.cpow_natCast]; norm_num
    rw [this]; push_cast; ring
  rw [h]; exact Complex.ofReal_re _

lemma f_eq {n : ℕ} (hn : 2 ≤ n) :
    (3 * z3) ^ ((1:ℝ)/3) * (Real.log n) ^ ((2:ℝ)/3) * (n:ℝ) ^ ((2:ℝ)/3) / 2 = 3 * Vn n := by
  have hz := z3_pos
  have he := ell_pos hn
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hn0 : (0:ℝ) < n := by positivity
  have hV := Vn_pos hn
  have hc := sn_cube hn
  have hA3 : ((3 * z3) ^ ((1:ℝ)/3) * (Real.log n) ^ ((2:ℝ)/3) * (n:ℝ) ^ ((2:ℝ)/3) / 2) ^ 3 =
      3 * z3 * (Real.log n)^2 * (n:ℝ)^2 / 8 := by
    have h1 : ((3 * z3) ^ ((1:ℝ)/3)) ^ 3 = 3 * z3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h2 : ((Real.log n) ^ ((2:ℝ)/3)) ^ 3 = (Real.log n)^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; norm_num
    have h3 : ((n:ℝ) ^ ((2:ℝ)/3)) ^ 3 = (n:ℝ)^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    calc _ = ((3 * z3) ^ ((1:ℝ)/3)) ^ 3 * ((Real.log n) ^ ((2:ℝ)/3)) ^ 3 * ((n:ℝ) ^ ((2:ℝ)/3)) ^ 3 / 8 := by ring
      _ = _ := by rw [h1, h2, h3]
  have hB3 : (3 * Vn n) ^ 3 = 3 * z3 * (Real.log n)^2 * (n:ℝ)^2 / 8 := by
    unfold Vn
    have hln : Real.log n = 3 * ell n := by unfold ell; ring
    rw [hln]
    have : (3 * ((n:ℝ) * sn n / 2)) ^ 3 = 27 / 8 * ((n:ℝ)^2 * (sn n ^ 3 * n)) := by ring
    rw [this, hc]; ring
  have hApos : 0 < (3 * z3) ^ ((1:ℝ)/3) * (Real.log n) ^ ((2:ℝ)/3) * (n:ℝ) ^ ((2:ℝ)/3) / 2 := by positivity
  exact (pow_left_inj₀ hApos.le (by positivity) (by norm_num : (3:ℕ) ≠ 0)).1 (hA3.trans hB3.symm)

end A318

open A318 in
theorem OMA.solution : type_of% @OMA.S_oeis_a318413.main := by
  have h := limit3
  have hq : ∀ n : ℕ, (OMA.S_oeis_a318413.a n : ℝ) = (((Pn n).coeff n : ℕ) : ℝ) := by
    intro n
    have h1 : OMA.S_oeis_a318413.a n = (((Pn n).coeff n : ℕ) : ℚ) := by
      rw [coeff_link n]
      unfold OMA.S_oeis_a318413.a
      rfl
    rw [h1]; push_cast; rfl
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h3 := h.div_const 3
    rw [div_self (by norm_num)] at h3
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    simp only [Pi.div_apply]
    rw [zeta_eq, f_eq hn, hq n]
    have hV := Vn_pos hn
    field_simp
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [zeta_eq, f_eq hn]
    have hV := Vn_pos hn
    positivity
