import OMAStatements.S_oeis_a097243
import Mathlib

namespace OMA.A097243

open Complex ModularForm


lemma q1_half : Function.Periodic.qParam 1 (I/2) = ((Real.exp (-Real.pi) : ℝ) : ℂ) := by
  simp only [Function.Periodic.qParam, ofReal_one, div_one]
  rw [Complex.ofReal_exp]; congr 1; push_cast
  ring_nf; rw [I_sq]; ring

lemma q1_two : Function.Periodic.qParam 1 (2*I) = (((Real.exp (-Real.pi))^4 : ℝ) : ℂ) := by
  simp only [Function.Periodic.qParam, ofReal_one, div_one]
  rw [← Real.exp_nat_mul, Complex.ofReal_exp]; congr 1; push_cast
  ring_nf; rw [I_sq]; ring

lemma eta_rel :
    (∏' n, (1 - eta_q n (I/2)))^8 =
      16 * Real.exp (-Real.pi) * (∏' n, (1 - eta_q n (2*I)))^8 := by
  have h := eta_comp_eq_csqrt_I_inv (show (2*I) ∈ UpperHalfPlane.upperHalfPlaneSet by simp [UpperHalfPlane.upperHalfPlaneSet])
  have e : (-1 / (2*I) : ℂ) = I/2 := by
    field_simp; ring_nf; simp
  simp only [Function.comp, e, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h
  have hs1 : sqrt I ^ 8 = 1 := by
    rw [sqrt_eq_exp I_ne_zero, ← exp_nat_mul, log_I,
      show ((8:ℕ):ℂ) * ((Real.pi:ℂ) / 2 * I / 2) = 2 * (Real.pi:ℂ) * I by push_cast; ring]
    exact exp_two_pi_mul_I
  have hs2 : sqrt (2*I) ^ 8 = 16 := by
    have : (2*I : ℂ) ≠ 0 := by simp
    rw [sqrt_eq_exp this, ← exp_nat_mul, show ((8:ℕ):ℂ) * (log (2*I) / 2) = (4:ℕ) * log (2*I) by push_cast; ring,
      exp_nat_mul, exp_log this]
    ring_nf; rw [show I ^ 4 = 1 from I_pow_four]; norm_num
  have a1 : (Function.Periodic.qParam 24 (I/2))^8 = ((Real.exp (-Real.pi/3) : ℝ) : ℂ) := by
    simp only [Function.Periodic.qParam]
    rw [← exp_nat_mul, Complex.ofReal_exp]; congr 1; push_cast
    ring_nf; rw [I_sq]; ring
  have a2 : (Function.Periodic.qParam 24 (2*I))^8 = ((Real.exp (-Real.pi/3) : ℝ) : ℂ) * ((Real.exp (-Real.pi) : ℝ) : ℂ) := by
    simp only [Function.Periodic.qParam]
    rw [← exp_nat_mul, Complex.ofReal_exp, Complex.ofReal_exp, ← exp_add]; congr 1; push_cast
    ring_nf; rw [I_sq]; ring
  have h8 := congrArg (fun x => x ^ 8) h
  simp only [ModularForm.eta, mul_pow, inv_pow, hs1, hs2, a1, a2] at h8
  have hE : ((Real.exp (-Real.pi/3) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact (Real.exp_pos _).ne'
  apply mul_left_cancel₀ hE
  linear_combination h8

open Filter Topology in
lemma limit_exists :
    ∃ L : ℝ, Tendsto (fun N : ℕ => (∏ n ∈ Finset.range N,
      ((1 + Real.exp (-Real.pi) ^ (n+1)) * (1 + Real.exp (-Real.pi) ^ (2*(n+1)))))^8)
        atTop (𝓝 L) ∧ 32 * Real.exp (-Real.pi) * L = 2 := by
  set t : ℝ := Real.exp (-Real.pi) with ht
  have tpos : 0 < t := Real.exp_pos _
  have hz1 : (I/2 : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simp [UpperHalfPlane.upperHalfPlaneSet]
  have hz2 : (2*I : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simp [UpperHalfPlane.upperHalfPlaneSet]
  have T1 := (multipliableLocallyUniformlyOn_eta.multipliable hz1).hasProd.tendsto_prod_nat
  have T2 := (multipliableLocallyUniformlyOn_eta.multipliable hz2).hasProd.tendsto_prod_nat
  set P1 := ∏' n, (1 - eta_q n (I/2)) with hP1
  set P4 := ∏' n, (1 - eta_q n (2*I)) with hP4
  have P1ne : P1 ≠ 0 := eta_tprod_ne_zero hz1
  have rel := eta_rel
  rw [← hP1, ← hP4] at rel
  have e1 : ∀ N, ∏ n ∈ Finset.range N, (1 - eta_q n (I/2)) =
      ((∏ n ∈ Finset.range N, (1 - t^(n+1)) : ℝ) : ℂ) := by
    intro N; push_cast
    refine Finset.prod_congr rfl fun n _ => ?_
    simp only [eta_q, q1_half, ← ht]
  have e2 : ∀ N, ∏ n ∈ Finset.range N, (1 - eta_q n (2*I)) =
      ((∏ n ∈ Finset.range N, (1 - (t^4)^(n+1)) : ℝ) : ℂ) := by
    intro N; push_cast
    refine Finset.prod_congr rfl fun n _ => ?_
    simp only [eta_q, q1_two, ← ht]; push_cast; rfl
  simp only [e1] at T1
  simp only [e2] at T2
  set A1 : ℕ → ℝ := fun N => ∏ n ∈ Finset.range N, (1 - t^(n+1)) with hA1
  set A4 : ℕ → ℝ := fun N => ∏ n ∈ Finset.range N, (1 - (t^4)^(n+1)) with hA4
  set Fp : ℕ → ℝ := fun N => ∏ n ∈ Finset.range N,
      ((1 + t ^ (n+1)) * (1 + t ^ (2*(n+1)))) with hFp
  have key : ∀ N, A4 N = A1 N * Fp N := by
    intro N
    simp only [hA1, hA4, hFp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ => ?_
    ring
  have hc : Tendsto (fun N => ((Fp N ^ 8 : ℝ) : ℂ)) atTop (𝓝 (P4^8 / P1^8)) := by
    have := (T2.pow 8).div (T1.pow 8) (pow_ne_zero 8 P1ne)
    refine this.congr fun N => ?_
    have hpos : 0 < A1 N := Finset.prod_pos fun n _ => by
      have : t ^ (n+1) < 1 := pow_lt_one₀ tpos.le (by
        rw [ht, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])) (by omega)
      linarith
    have hne : ((A1 N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    simp only [Pi.div_apply]
    rw [show ∏ n ∈ Finset.range N, (1 - (t^4)^(n+1)) = A4 N from rfl,
      show ∏ n ∈ Finset.range N, (1 - t^(n+1)) = A1 N from rfl, key]
    push_cast
    field_simp
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Tendsto (fun N => Fp N ^ 8) atTop (𝓝 L) :=
    ⟨(P4^8 / P1^8).re, by
      have := (Complex.continuous_re.tendsto _).comp hc
      exact this.congr fun N => Complex.ofReal_re _⟩
  have hc2 : Tendsto (fun N => ((Fp N ^ 8 : ℝ) : ℂ)) atTop (𝓝 (L : ℂ)) :=
    (Complex.continuous_ofReal.tendsto L).comp hL
  have hceq : P4^8 / P1^8 = (L : ℂ) := tendsto_nhds_unique hc hc2
  refine ⟨L, hL, ?_⟩
  have h8 : P1^8 ≠ 0 := pow_ne_zero 8 P1ne
  have : (L : ℂ) * (16 * (t : ℂ)) = 1 := by
    rw [← hceq, ht]
    rw [rel] at h8 ⊢
    have : P4 ^ 8 ≠ 0 := fun h => h8 (by rw [h]; ring)
    have hP4ne : P4 ≠ 0 := fun h => this (by rw [h]; ring)
    field_simp
  have h2 : L * (16 * t) = 1 := by exact_mod_cast this
  linarith

open Polynomial in
noncomputable def F (n : ℕ) : ℤ[X] := ((1 + X ^ n) * (1 + X ^ (2 * n))) ^ 8

open Polynomial in
noncomputable def g (N : ℕ) : ℤ[X] := ∏ n ∈ Finset.Icc 1 N, F n

open Polynomial in
lemma nn_mul {p q : ℤ[X]} (hp : ∀ j, 0 ≤ p.coeff j) (hq : ∀ j, 0 ≤ q.coeff j) :
    ∀ j, 0 ≤ (p * q).coeff j := by
  intro j; rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

open Polynomial in
lemma nn_one : ∀ j, 0 ≤ (1 : ℤ[X]).coeff j := by
  intro j; rw [coeff_one]; split_ifs <;> norm_num

open Polynomial in
lemma nn_pow {p : ℤ[X]} (hp : ∀ j, 0 ≤ p.coeff j) (k : ℕ) : ∀ j, 0 ≤ (p ^ k).coeff j := by
  induction k with
  | zero => simpa using nn_one
  | succ k ih => rw [pow_succ]; exact nn_mul ih hp

open Polynomial in
lemma coeff_nonneg_F (n j : ℕ) : 0 ≤ (F n).coeff j := by
  have h1 : ∀ m : ℕ, ∀ j, 0 ≤ (1 + X ^ m : ℤ[X]).coeff j := by
    intro m j; rw [coeff_add, coeff_one, coeff_X_pow]; split_ifs <;> norm_num
  exact nn_pow (nn_mul (h1 n) (h1 (2*n))) 8 j

open Polynomial in
lemma coeff_nonneg_g (N j : ℕ) : 0 ≤ (g N).coeff j := by
  have : ∀ j, 0 ≤ (g N).coeff j :=
    Finset.prod_induction _ (fun p : ℤ[X] => ∀ j, 0 ≤ p.coeff j)
      (fun a b ha hb => nn_mul ha hb) nn_one (fun n _ => coeff_nonneg_F n)
  exact this j

open Polynomial in
lemma F_eq (m : ℕ) : ∃ h : ℤ[X], F m = 1 + X ^ m * h := by
  have this : (1 + X ^ m * (1 + X ^ m + X ^ (2*m)) : ℤ[X]) = (1 + X ^ m) * (1 + X ^ (2 * m)) := by
    ring
  obtain ⟨h, hh⟩ := sub_dvd_pow_sub_pow ((1 + X ^ m) * (1 + X ^ (2 * m)) : ℤ[X]) 1 8
  refine ⟨h * (1 + X ^ m + X ^ (2*m)), ?_⟩
  rw [one_pow] at hh
  unfold F
  linear_combination hh - h * this

open Polynomial in
lemma coeff_stable (N j : ℕ) (h : j ≤ N) : (g N).coeff j = (g j).coeff j := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    obtain ⟨h, hh⟩ := F_eq (N+1)
    rw [g, Finset.prod_Icc_succ_top (by omega), ← g, hh, mul_add, mul_one, coeff_add, ih,
      show g N * (X ^ (N+1) * h) = X ^ (N+1) * (g N * h) by ring, coeff_X_pow_mul',
      if_neg (by omega), add_zero]

open Polynomial in
lemma aeval_g (x : ℝ) (N : ℕ) :
    aeval x (g N) = ∏ n ∈ Finset.Icc 1 N, ((1 + x ^ n) * (1 + x ^ (2 * n))) ^ 8 := by
  simp [g, F, map_prod]

lemma prod_Icc_range (f : ℕ → ℝ) (N : ℕ) :
    ∏ n ∈ Finset.Icc 1 N, f n = ∏ n ∈ Finset.range N, f (n+1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

open Polynomial in
lemma bound_half (N : ℕ) : aeval (1/2 : ℝ) (g N) ≤ Real.exp 32 := by
  rw [aeval_g]
  have hs : ∑ n ∈ Finset.Icc 1 N, ((1:ℝ)/2) ^ n ≤ 2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (sum_geometric_two_le (N+1))
    intro n hn; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  calc ∏ n ∈ Finset.Icc 1 N, ((1 + ((1:ℝ)/2) ^ n) * (1 + ((1:ℝ)/2) ^ (2 * n))) ^ 8
    _ ≤ ∏ n ∈ Finset.Icc 1 N, Real.exp (16 * ((1:ℝ)/2) ^ n) := by
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have a1 : (1:ℝ) + (1/2)^n ≤ Real.exp ((1/2)^n) := by linarith [Real.add_one_le_exp (((1:ℝ)/2)^n)]
        have a2 : (1:ℝ) + (1/2)^(2*n) ≤ Real.exp ((1/2)^n) := by
          have : ((1:ℝ)/2)^(2*n) ≤ (1/2)^n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith [Real.add_one_le_exp (((1:ℝ)/2)^(2*n))]
        calc ((1 + ((1:ℝ)/2) ^ n) * (1 + ((1:ℝ)/2) ^ (2 * n))) ^ 8
            ≤ (Real.exp ((1/2)^n) * Real.exp ((1/2)^n)) ^ 8 := by
              gcongr
          _ = Real.exp (16 * ((1:ℝ)/2) ^ n) := by
              rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ = Real.exp (∑ n ∈ Finset.Icc 1 N, 16 * ((1:ℝ)/2) ^ n) := by rw [Real.exp_sum]
    _ ≤ Real.exp 32 := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]; linarith

open Polynomial Filter Topology in
lemma series (t : ℝ) (t0 : 0 < t) (ht : 2 * t < 1) (L : ℝ)
    (hL : Tendsto (fun N => aeval t (g N)) atTop (𝓝 L)) :
    HasSum (fun j : ℕ => ((g j).coeff j : ℝ) * t ^ j) L := by
  have hc0 : ∀ N j, (0 : ℝ) ≤ ((g N).coeff j : ℝ) := fun N j => by exact_mod_cast coeff_nonneg_g N j
  have cN : ∀ N j, j ≤ N → (((g N).coeff j : ℤ) : ℝ) = ((g j).coeff j : ℝ) := by
    intro N j h; rw [coeff_stable N j h]
  have expand : ∀ N (x : ℝ) D, (g N).natDegree < D →
      aeval x (g N) = ∑ j ∈ Finset.range D, ((g N).coeff j : ℝ) * x ^ j := by
    intro N x D hD
    rw [aeval_eq_sum_range' hD]
    simp [zsmul_eq_mul]
  set S : ℕ → ℝ := fun M => ∑ j ∈ Finset.range (M+1), ((g j).coeff j : ℝ) * t ^ j with hS
  have upper : ∀ M, S M ≤ L := by
    intro M
    refine ge_of_tendsto hL ?_
    filter_upwards [eventually_ge_atTop M] with N hN
    rw [expand N t ((g N).natDegree + 1 + M) (by omega)]
    calc S M = ∑ j ∈ Finset.range (M+1), ((g N).coeff j : ℝ) * t ^ j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [cN N j (by simp at hj; omega)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) fun j _ _ => mul_nonneg (hc0 N j) (by positivity)
  have lower : ∀ M, aeval t (g M) ≤ S M + Real.exp 32 * (2 * t) ^ M := by
    intro M
    have hD : (g M).natDegree < (g M).natDegree + 1 + M := by omega
    rw [expand M t _ hD]
    rw [← Finset.sum_range_add_sum_Ico _ (show M + 1 ≤ (g M).natDegree + 1 + M by omega)]
    have h1 : ∑ j ∈ Finset.range (M+1), ((g M).coeff j : ℝ) * t ^ j = S M := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [cN M j (by simp at hj; omega)]
    rw [h1]
    have h2 : ∑ j ∈ Finset.Ico (M+1) ((g M).natDegree + 1 + M), ((g M).coeff j : ℝ) * t ^ j ≤
        (2 * t) ^ M * aeval (1/2 : ℝ) (g M) := by
      rw [expand M (1/2) _ hD, Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun j hj => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le _) |>.trans
          (by intro x hx; simp at hx ⊢; omega)) (fun j _ _ => by
            have := hc0 M j; positivity))
      have hj1 : M + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have : t ^ j = (2 * t) ^ j * (1/2) ^ j := by rw [← mul_pow]; congr 1; ring
      have hle : (2 * t) ^ j ≤ (2 * t) ^ M :=
        pow_le_pow_of_le_one (by positivity) ht.le (by omega)
      have hnn : 0 ≤ ((g M).coeff j : ℝ) * (1/2) ^ j := by have := hc0 M j; positivity
      have h5 := mul_le_mul_of_nonneg_left hle hnn
      rw [this]
      nlinarith [h5]
    have h3 := bound_half M
    have h4 : (0:ℝ) ≤ (2 * t) ^ M := by positivity
    nlinarith
  have geom : Tendsto (fun M : ℕ => Real.exp 32 * (2 * t) ^ M) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ht).const_mul (Real.exp 32)
    simpa using this
  have hS : Tendsto S atTop (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun M => aeval t (g M) - Real.exp 32 * (2 * t) ^ M)
      (h := fun _ => L) ?_ tendsto_const_nhds (fun M => ?_) upper
    · simpa using hL.sub geom
    · linarith [lower M]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => mul_nonneg (by
    have := hc0 j j; exact this) (by positivity))]
  exact (tendsto_add_atTop_iff_nat 1).mp hS

open Polynomial Filter Topology in
lemma a_succ (n : ℕ) : OMA.S_oeis_a097243.a (n+1) = 32 * (g n).coeff n := by
  have h1 : (g (n+1)).coeff n = (g n).coeff n := coeff_stable (n+1) n (by omega)
  have h2 : OMA.S_oeis_a097243.polyTrunc (n+1) = 1 + 32 * X * g (n+1) := rfl
  unfold OMA.S_oeis_a097243.a
  rw [h2, mul_assoc, coeff_add, coeff_one, if_neg (by omega), zero_add,
    show (32 : ℤ[X]) = C 32 by simp, coeff_C_mul, coeff_X_mul, h1]

lemma a_zero : OMA.S_oeis_a097243.a 0 = 1 := by
  simp [OMA.S_oeis_a097243.a, OMA.S_oeis_a097243.polyTrunc]

end OMA.A097243

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a097243.main := by
  obtain ⟨L, hL, hL2⟩ := OMA.A097243.limit_exists
  set t : ℝ := Real.exp (-Real.pi) with ht
  have t0 : 0 < t := Real.exp_pos _
  have t2 : 2 * t < 1 := by
    have : (2:ℝ) < Real.exp Real.pi := by linarith [Real.add_one_lt_exp Real.pi_pos.ne', Real.pi_gt_three]
    have h3 : t * Real.exp Real.pi = 1 := by rw [ht, ← Real.exp_add]; simp
    nlinarith [Real.exp_pos Real.pi]
  have hL' : Tendsto (fun N => Polynomial.aeval t (OMA.A097243.g N)) atTop (𝓝 L) := by
    refine hL.congr fun N => ?_
    rw [OMA.A097243.aeval_g, OMA.A097243.prod_Icc_range, Finset.prod_pow]
  have hs := OMA.A097243.series t t0 t2 L hL'
  have hs2 := hs.mul_left (32 * t)
  have key : ∀ n : ℕ, (OMA.S_oeis_a097243.a (n+1) : ℝ) / Real.exp (((n+1 : ℕ) : ℝ) * Real.pi)
      = 32 * t * (((OMA.A097243.g n).coeff n : ℝ) * t ^ n) := by
    intro n
    rw [OMA.A097243.a_succ, div_eq_mul_inv, ← Real.exp_neg, show -(((n+1 : ℕ) : ℝ) * Real.pi)
      = ((n+1 : ℕ) : ℝ) * (-Real.pi) by ring, Real.exp_nat_mul, ← ht]
    push_cast; ring
  have h3 : HasSum (fun n : ℕ => (OMA.S_oeis_a097243.a (n+1) : ℝ) / Real.exp (((n+1 : ℕ) : ℝ) * Real.pi)) 2 := by
    simp only [key]
    have : 32 * t * L = 2 := by linarith
    rwa [this] at hs2
  refine (hasSum_nat_add_iff' 1).mp ?_
  norm_num [OMA.A097243.a_zero]
  push_cast at h3
  exact h3
