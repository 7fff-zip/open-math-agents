import OMAStatements.S_oeis_a318414

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace A318414Proof

open Filter Topology
open OMA.S_oeis_a318414

/-! ### Part 1: `zeta3` and alternating series `∑ (-1)^(r-1) / r^3 = (3/4) * zeta3` -/

lemma summable_inv_cube : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) := by
  simp only [one_div]
  exact Real.summable_nat_pow_inv.mpr (by norm_num)

lemma hasSum_inv_cube_zeta3 : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) zeta3 := by
  have h1 : (1 : ℝ) < ((3 : ℂ)).re := by norm_num
  have hzeta : riemannZeta (3 : ℂ) = ∑' n : ℕ, 1 / (n : ℂ) ^ (3 : ℂ) :=
    zeta_eq_tsum_one_div_nat_cpow h1
  have hterm : (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (3 : ℂ)) =
      (fun n : ℕ => (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ)) := by
    funext n
    have hpow : (n : ℂ) ^ (3 : ℂ) = ((n : ℝ) ^ 3 : ℂ) := by
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      push_cast
      rfl
    rw [hpow]
    push_cast
    rfl
  have hsumC : HasSum (fun n : ℕ => (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ)) (riemannZeta 3) := by
    have h0 : HasSum (fun n : ℕ => (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ))
        ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) :=
      Complex.ofRealCLM.hasSum summable_inv_cube.hasSum
    have hts : riemannZeta (3 : ℂ) = ∑' n : ℕ, (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
      rw [hzeta, hterm]
    rw [hts, h0.tsum_eq]
    exact h0
  have hre : HasSum (fun n : ℕ => (Complex.reCLM (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ)))
      (Complex.reCLM (riemannZeta 3)) := Complex.reCLM.hasSum hsumC
  have heq : (fun n : ℕ => (Complex.reCLM (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ))) =
      (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) := by
    funext n
    exact Complex.ofReal_re _
  rw [heq] at hre
  exact hre

lemma one_le_zeta3 : (1 : ℝ) ≤ zeta3 := by
  have h := summable_inv_cube.le_tsum (i := 1) (fun n _ => by positivity)
  rw [hasSum_inv_cube_zeta3.tsum_eq] at h
  simpa using h

lemma zeta3_pos : 0 < zeta3 := lt_of_lt_of_le zero_lt_one one_le_zeta3

noncomputable def Z3 (N : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 N, (1 : ℝ) / (r : ℝ) ^ 3

noncomputable def alt3 (R : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ (r - 1) / (r : ℝ) ^ 3

lemma Z3_eq_sum_range (N : ℕ) :
    Z3 N = ∑ r ∈ Finset.range (N + 1), (1 : ℝ) / (r : ℝ) ^ 3 := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_pow (by norm_num : 3 ≠ 0), div_zero, add_zero, Z3]
  refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_Icc] at hr
    simp only [Finset.mem_range]
    omega
  · intro r1 hr1 r2 hr2 h
    simp only [Finset.mem_Icc] at hr1 hr2
    omega
  · intro b hb
    simp only [Finset.mem_range] at hb
    exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro r hr
    simp only [Finset.mem_Icc] at hr
    have h1 : r - 1 + 1 = r := by omega
    rw [h1]

lemma tendsto_Z3 : Tendsto Z3 atTop (nhds zeta3) := by
  have h := hasSum_inv_cube_zeta3.tendsto_sum_nat
  have h' : Tendsto (fun N => ∑ r ∈ Finset.range (N + 1), (1 : ℝ) / (r : ℝ) ^ 3)
      atTop (nhds zeta3) := h.comp (tendsto_add_atTop_nat 1)
  have heq : Z3 = fun N => ∑ r ∈ Finset.range (N + 1), (1 : ℝ) / (r : ℝ) ^ 3 :=
    funext Z3_eq_sum_range
  rw [heq]
  exact h'

lemma alt3_two_mul (K : ℕ) :
    alt3 (2 * K) = Z3 (2 * K) - (1 / 4 : ℝ) * Z3 K := by
  induction K with
  | zero => simp [alt3, Z3]
  | succ K ih =>
    have hIcc2 : Finset.Icc 1 (2 * (K + 1)) =
        insert (2 * K + 2) (insert (2 * K + 1) (Finset.Icc 1 (2 * K))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hIcc1 : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : (2 * K + 1) ∉ Finset.Icc 1 (2 * K) := by simp
    have hnot2 : (2 * K + 2) ∉ insert (2 * K + 1) (Finset.Icc 1 (2 * K)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnotK : (K + 1) ∉ Finset.Icc 1 K := by simp
    simp only [alt3, Z3] at ih ⊢
    rw [hIcc2, hIcc1, Finset.sum_insert hnot2, Finset.sum_insert hnot1,
      Finset.sum_insert hnot2, Finset.sum_insert hnot1, Finset.sum_insert hnotK, ih]
    have heven : (-1 : ℝ) ^ (2 * K + 1 - 1) = 1 := by
      rw [show 2 * K + 1 - 1 = 2 * K by omega, pow_mul]
      norm_num
    have hodd : (-1 : ℝ) ^ (2 * K + 2 - 1) = -1 := by
      rw [show 2 * K + 2 - 1 = 2 * K + 1 by omega, pow_succ, pow_mul]
      norm_num
    rw [heven, hodd]
    push_cast
    have hpos1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < 2 * (K : ℝ) + 2 := by linarith
    have hpos3 : (0 : ℝ) < 2 * (K : ℝ) + 1 := by linarith
    field_simp [hpos1.ne', hpos2.ne', hpos3.ne']
    ring

lemma tendsto_alt3_even :
    Tendsto (fun K : ℕ => alt3 (2 * K)) atTop (nhds ((3 / 4 : ℝ) * zeta3)) := by
  have h1 : Tendsto (fun K : ℕ => Z3 (2 * K)) atTop (nhds zeta3) :=
    tendsto_Z3.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega)
      (fun b => ⟨b, by omega⟩))
  have h2 : Tendsto (fun K : ℕ => Z3 (2 * K) - (1 / 4 : ℝ) * Z3 K) atTop
      (nhds (zeta3 - (1 / 4 : ℝ) * zeta3)) :=
    h1.sub (tendsto_Z3.const_mul _)
  have heq : zeta3 - (1 / 4 : ℝ) * zeta3 = (3 / 4 : ℝ) * zeta3 := by ring
  rw [heq] at h2
  simpa [alt3_two_mul] using h2

lemma tendsto_alt3_odd :
    Tendsto (fun K : ℕ => alt3 (2 * K + 1)) atTop (nhds ((3 / 4 : ℝ) * zeta3)) := by
  have hstep : ∀ K : ℕ, alt3 (2 * K + 1) = alt3 (2 * K) + 1 / ((2 * K + 1 : ℕ) : ℝ) ^ 3 := by
    intro K
    have hIcc : Finset.Icc 1 (2 * K + 1) = insert (2 * K + 1) (Finset.Icc 1 (2 * K)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (2 * K + 1) ∉ Finset.Icc 1 (2 * K) := by simp
    simp only [alt3]
    rw [hIcc, Finset.sum_insert hnot]
    have heven : (-1 : ℝ) ^ (2 * K + 1 - 1) = 1 := by
      rw [show 2 * K + 1 - 1 = 2 * K by omega, pow_mul]; norm_num
    rw [heven, add_comm]
  have hzero : Tendsto (fun K : ℕ => (1 : ℝ) / ((2 * K + 1 : ℕ) : ℝ) ^ 3) atTop (nhds 0) := by
    have h1 : Tendsto (fun K : ℕ => ((2 * K + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) (fun b => ⟨b, by omega⟩))
    have h3 : Tendsto (fun K : ℕ => ((2 * K + 1 : ℕ) : ℝ) ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp h1
    exact tendsto_const_nhds.div_atTop h3
  simpa [hstep, add_zero] using tendsto_alt3_even.add hzero

/-! ### Part 2: Alternating bounds for `u / (1 + u)` and `Real.log (1 + u)` -/

lemma geom_alt_id (R : ℕ) (u : ℝ) :
    (1 + u) * (∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ (r - 1) * u ^ r) = u - (-u) ^ R * u := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hIcc : Finset.Icc 1 (R + 1) = insert (R + 1) (Finset.Icc 1 R) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : R + 1 ∉ Finset.Icc 1 R := by simp
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    have hsign : (-1 : ℝ) ^ R * u ^ (R + 1) = (-u) ^ R * u := by
      rw [pow_succ, neg_eq_neg_one_mul, mul_pow]
      ring
    rw [show R + 1 - 1 = R by omega, hsign, pow_succ]
    ring

lemma geom_alt_even_le (K : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) * u ^ r ≤ u / (1 + u) := by
  have hpos : 0 < 1 + u := by linarith
  rw [le_div_iff₀ hpos, mul_comm, geom_alt_id]
  have hnonneg : 0 ≤ (-u) ^ (2 * K) * u := by
    rw [pow_mul, neg_sq]
    positivity
  linarith

lemma geom_alt_odd_ge (K : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    u / (1 + u) ≤ ∑ r ∈ Finset.Icc 1 (2 * K + 1), (-1 : ℝ) ^ (r - 1) * u ^ r := by
  have hpos : 0 < 1 + u := by linarith
  rw [div_le_iff₀ hpos, mul_comm, geom_alt_id]
  have hnonpos : (-u) ^ (2 * K + 1) * u ≤ 0 := by
    rw [pow_succ, pow_mul, neg_sq]
    have : 0 ≤ (u ^ 2) ^ K * u * u := by positivity
    linarith
  linarith

lemma hasDerivAt_log_sub_alt (R : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun t => Real.log (1 + t) -
        ∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ (r - 1) * t ^ r / (r : ℝ))
      ((-x) ^ R / (1 + x)) x := by
  have hpos : 0 < 1 + x := by linarith
  have h1 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
    have := (hasDerivAt_id x).const_add 1
    simpa using this.log hpos.ne'
  have h2 : HasDerivAt (fun t => ∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ (r - 1) * t ^ r / (r : ℝ))
      (∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ (r - 1) * x ^ (r - 1)) x := by
    refine HasDerivAt.fun_sum fun r hr => ?_
    have hrpos : (r : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hr).1
      positivity
    have hp : HasDerivAt (fun t => (-1 : ℝ) ^ (r - 1) * t ^ r / (r : ℝ))
        ((-1 : ℝ) ^ (r - 1) * ((r : ℝ) * x ^ (r - 1)) / (r : ℝ)) x :=
      ((hasDerivAt_pow r x).const_mul ((-1 : ℝ) ^ (r - 1))).div_const (r : ℝ)
    have hval : (-1 : ℝ) ^ (r - 1) * ((r : ℝ) * x ^ (r - 1)) / (r : ℝ) =
        (-1 : ℝ) ^ (r - 1) * x ^ (r - 1) := by
      field_simp [hrpos]
    rwa [hval] at hp
  have h3 := h1.sub h2
  have hgeom : ∀ M : ℕ, (1 + x) * (∑ r ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (r - 1) * x ^ (r - 1)) =
      1 - (-x) ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
      rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
      rw [show M + 1 - 1 = M by omega]
      have hsign : (-1 : ℝ) ^ M * x ^ M = (-x) ^ M := by
        rw [← mul_pow]; ring_nf
      rw [hsign, pow_succ]
      ring
  have hgeomR := hgeom R
  have hval : 1 / (1 + x) - ∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ (r - 1) * x ^ (r - 1) =
      (-x) ^ R / (1 + x) := by
    field_simp [hpos.ne']
    linarith
  rw [← hval]
  exact h3

lemma log_alt_even_le (K : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) * u ^ r / (r : ℝ) ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) -
    ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) * t ^ r / (r : ℝ)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx
      exact (hasDerivAt_log_sub_alt (2 * K) x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hasDerivAt_log_sub_alt (2 * K) x (le_of_lt (by simpa using hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa using hx)
      rw [(hasDerivAt_log_sub_alt (2 * K) x hx0).deriv]
      rw [pow_mul, neg_sq]
      positivity
  have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  have hf0 : f 0 = 0 := by
    simp only [f, add_zero, Real.log_one, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr1 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
    simp [zero_pow hr1]
  rw [hf0] at h0
  linarith

lemma log_alt_odd_ge (K : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ ∑ r ∈ Finset.Icc 1 (2 * K + 1), (-1 : ℝ) ^ (r - 1) * u ^ r / (r : ℝ) := by
  let f : ℝ → ℝ := fun t =>
    (∑ r ∈ Finset.Icc 1 (2 * K + 1), (-1 : ℝ) ^ (r - 1) * t ^ r / (r : ℝ)) - Real.log (1 + t)
  have hfd : ∀ x, 0 ≤ x → HasDerivAt f (-((-x) ^ (2 * K + 1) / (1 + x))) x := by
    intro x hx
    have h := (hasDerivAt_log_sub_alt (2 * K + 1) x hx).neg
    have hfun : (fun t => -(Real.log (1 + t) -
        ∑ r ∈ Finset.Icc 1 (2 * K + 1), (-1 : ℝ) ^ (r - 1) * t ^ r / (r : ℝ))) = f := by
      funext t; dsimp [f]; ring
    rwa [← hfun]
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx
      exact (hfd x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hfd x (le_of_lt (by simpa using hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa using hx)
      rw [(hfd x hx0).deriv]
      rw [pow_succ, pow_mul, neg_sq]
      have hpos : 0 < 1 + x := by linarith
      have hnum : 0 ≤ (x ^ 2) ^ K * x := by positivity
      have : -((x ^ 2) ^ K * (-x) / (1 + x)) = (x ^ 2) ^ K * x / (1 + x) := by ring
      rw [this]
      exact div_nonneg hnum hpos.le
  have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  have hf0 : f 0 = 0 := by
    simp only [f, add_zero, Real.log_one, sub_zero]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr1 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
    simp [zero_pow hr1]
  rw [hf0] at h0
  linarith

/-! ### Part 3: Harmonic, log-harmonic, and exponential elementary bounds -/

noncomputable def Hsum (M : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ)

noncomputable def Lsum (M : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 M, Real.log (i : ℝ) / (i : ℝ)

lemma log_step_le (i : ℕ) (hi : 1 ≤ i) :
    Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ) ≤ 1 / (i : ℝ) := by
  have hi0 : (0 : ℝ) < i := by positivity
  have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by linarith
  rw [Nat.cast_add, Nat.cast_one, ← Real.log_div hi1.ne' hi0.ne']
  have h := Real.log_le_sub_one_of_pos (div_pos hi1 hi0)
  have hdiv : ((i : ℝ) + 1) / (i : ℝ) - 1 = 1 / (i : ℝ) := by field_simp; ring
  linarith

lemma inv_le_log_step (i : ℕ) (hi : 1 ≤ i) :
    1 / ((i + 1 : ℕ) : ℝ) ≤ Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ) := by
  have hi0 : (0 : ℝ) < i := by positivity
  have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by linarith
  rw [Nat.cast_add, Nat.cast_one]
  have h := Real.log_le_sub_one_of_pos (div_pos hi0 hi1)
  rw [Real.log_div hi0.ne' hi1.ne'] at h
  have hdiv : (i : ℝ) / ((i : ℝ) + 1) - 1 = -(1 / ((i : ℝ) + 1)) := by field_simp; ring
  linarith

lemma log_add_one_le_Hsum (M : ℕ) : Real.log ((M + 1 : ℕ) : ℝ) ≤ Hsum M := by
  induction M with
  | zero => simp [Hsum]
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    simp only [Hsum] at ih ⊢
    rw [hIcc, Finset.sum_insert hnot]
    have hstep := log_step_le (M + 1) (by omega)
    linarith

lemma Hsum_le_log_add_one (M : ℕ) (hM : 1 ≤ M) : Hsum M ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp [Hsum]
  | succ M hM ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    simp only [Hsum] at ih ⊢
    rw [hIcc, Finset.sum_insert hnot]
    have hstep := inv_le_log_step M hM
    linarith

lemma sum_inv_sq_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) ^ 2 ≤ 2 - 1 / (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hM0 : (0 : ℝ) < M := by positivity
    have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by linarith
    have hstep : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      have hdiff : 1 / (M : ℝ) - 1 / ((M : ℝ) + 1) = 1 / ((M : ℝ) * ((M : ℝ) + 1)) := by
        field_simp; ring
      rw [hdiff]
      gcongr
      nlinarith
    linarith

lemma log_sq_le_two_Lsum_add (M : ℕ) :
    (Real.log ((M + 1 : ℕ) : ℝ)) ^ 2 ≤
      2 * Lsum M + ∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) ^ 2 := by
  induction M with
  | zero => simp [Lsum]
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    simp only [Lsum] at ih ⊢
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot]
    set a := Real.log ((M + 1 : ℕ) : ℝ)
    set b := Real.log ((M + 2 : ℕ) : ℝ)
    have ha0 : 0 ≤ a := Real.log_nonneg (by norm_cast; omega)
    have hd0 : 0 ≤ b - a := by
      have : ((M + 1 : ℕ) : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by norm_cast; omega
      linarith [Real.log_le_log (by positivity) this]
    have hd1 : b - a ≤ 1 / ((M + 1 : ℕ) : ℝ) := log_step_le (M + 1) (by omega)
    have hsq : b ^ 2 - a ^ 2 = (b - a) * (2 * a + (b - a)) := by ring
    have hbd : (b - a) * (2 * a + (b - a)) ≤
        (1 / ((M + 1 : ℕ) : ℝ)) * (2 * a + 1 / ((M + 1 : ℕ) : ℝ)) := by
      exact mul_le_mul hd1 (by linarith) (by linarith) (by positivity)
    have hrhs : (1 / ((M + 1 : ℕ) : ℝ)) * (2 * a + 1 / ((M + 1 : ℕ) : ℝ)) =
        2 * (a / ((M + 1 : ℕ) : ℝ)) + 1 / ((M + 1 : ℕ) : ℝ) ^ 2 := by ring
    linarith

lemma Lsum_ge (M : ℕ) (hM : 1 ≤ M) :
    (1 / 2 : ℝ) * (Real.log ((M + 1 : ℕ) : ℝ)) ^ 2 - 1 ≤ Lsum M := by
  have h1 := log_sq_le_two_Lsum_add M
  have h2 := sum_inv_sq_le M hM
  have hpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  linarith

lemma two_Lsum_sub_log_sq_le (M : ℕ) (hM : 1 ≤ M) :
    2 * Lsum M - (Real.log (M : ℝ)) ^ 2 ≤ 1 - 1 / (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp [Lsum]
  | succ M hM ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    simp only [Lsum] at ih ⊢
    rw [hIcc, Finset.sum_insert hnot]
    set a := Real.log (M : ℝ)
    set b := Real.log ((M + 1 : ℕ) : ℝ)
    have ha0 : 0 ≤ a := Real.log_nonneg (by norm_cast)
    have hb0 : 0 ≤ b := Real.log_nonneg (by norm_cast; omega)
    have hd_lo : 1 / ((M + 1 : ℕ) : ℝ) ≤ b - a := inv_le_log_step M hM
    have hd_hi : b - a ≤ 1 / (M : ℝ) := log_step_le M hM
    have hsq : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
    have hsum_lo : 2 * b - 1 / (M : ℝ) ≤ b + a := by linarith
    have hba0 : 0 ≤ b + a := by linarith
    have h1 : (1 / ((M + 1 : ℕ) : ℝ)) * (b + a) ≤ (b - a) * (b + a) :=
      mul_le_mul_of_nonneg_right hd_lo hba0
    have h2 : (1 / ((M + 1 : ℕ) : ℝ)) * (2 * b - 1 / (M : ℝ)) ≤
        (1 / ((M + 1 : ℕ) : ℝ)) * (b + a) :=
      mul_le_mul_of_nonneg_left hsum_lo (by positivity)
    have hfrac : 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) =
        1 / ((M + 1 : ℕ) : ℝ) * (1 / (M : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_one]
      have hM0 : (0 : ℝ) < M := by positivity
      have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by linarith
      field_simp; ring
    have hprod : (1 / ((M + 1 : ℕ) : ℝ)) * (2 * b - 1 / (M : ℝ)) =
        2 * (b / ((M + 1 : ℕ) : ℝ)) - 1 / ((M + 1 : ℕ) : ℝ) * (1 / (M : ℝ)) := by ring
    linarith

lemma Lsum_le (M : ℕ) (hM : 1 ≤ M) :
    Lsum M ≤ (1 / 2 : ℝ) * (Real.log (M : ℝ)) ^ 2 + 1 / 2 := by
  have h := two_Lsum_sub_log_sq_le M hM
  have hpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  linarith

/-! ### Part 4: Exponential elementary bounds -/

lemma one_sub_exp_neg_le (u : ℝ) : 1 - Real.exp (-u) ≤ u := by
  linarith [Real.add_one_le_exp (-u)]

lemma mul_exp_neg_half_le_one_sub_exp_neg (u : ℝ) (hu : 0 ≤ u) :
    u * Real.exp (-u / 2) ≤ 1 - Real.exp (-u) := by
  suffices h : u ≤ Real.exp (u / 2) - Real.exp (-u / 2) by
    have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-u / 2)).le
    have h1 : (Real.exp (u / 2) - Real.exp (-u / 2)) * Real.exp (-u / 2) = 1 - Real.exp (-u) := by
      rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
      ring_nf
      simp
    linarith
  let f : ℝ → ℝ := fun x => Real.exp (x / 2) - Real.exp (-x / 2) - x
  have hderiv : ∀ x, HasDerivAt f ((1 / 2 : ℝ) * (Real.exp (x / 2) + Real.exp (-x / 2) - 2)) x := by
    intro x
    have h1 : HasDerivAt (fun t => Real.exp (t / 2)) (Real.exp (x / 2) * (1 / 2)) x := by
      have := ((hasDerivAt_id x).div_const (2 : ℝ)).exp
      simpa [mul_comm] using this
    have h2 : HasDerivAt (fun t => Real.exp (-t / 2)) (Real.exp (-x / 2) * (-1 / 2)) x := by
      have := ((hasDerivAt_id x).neg.div_const (2 : ℝ)).exp
      simpa [neg_div, mul_comm] using this
    have h3 := (h1.sub h2).sub (hasDerivAt_id x)
    have hval : Real.exp (x / 2) * (1 / 2) - Real.exp (-x / 2) * (-1 / 2) - 1 =
        (1 / 2 : ℝ) * (Real.exp (x / 2) + Real.exp (-x / 2) - 2) := by ring
    rwa [hval] at h3
  have hmono : Monotone f := monotone_of_deriv_nonneg (fun x => (hderiv x).differentiableAt) fun x => by
    rw [(hderiv x).deriv]
    have hsq : Real.exp (x / 2) + Real.exp (-x / 2) - 2 =
        (Real.exp (x / 4) - Real.exp (-x / 4)) ^ 2 := by
      rw [sub_sq, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      have h1 : (2 : ℕ) * (x / 4) = x / 2 := by push_cast; ring
      have h2 : (2 : ℕ) * (-x / 4) = -x / 2 := by push_cast; ring
      have h3 : x / 4 + -x / 4 = 0 := by ring
      rw [h1, h2, h3, Real.exp_zero, mul_one]
      ring
    rw [hsq]
    positivity
  have h0 : f 0 ≤ f u := hmono hu
  simp only [f, zero_div, neg_zero, Real.exp_zero, sub_self, sub_zero] at h0
  linarith

lemma one_half_le_one_sub_exp_neg (u : ℝ) (hu : 1 ≤ u) :
    (1 / 2 : ℝ) ≤ 1 - Real.exp (-u) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : Real.exp 1 ≤ Real.exp u := Real.exp_le_exp.mpr hu
  have h3 : (2 : ℝ) ≤ Real.exp u := le_trans h1 h2
  have h4 : Real.exp (-u) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  linarith

lemma exp_half_add_exp_neg_half_le (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (u / 2) + Real.exp (-u / 2) ≤ 2 + u := by
  have h1 : 1 - u / 2 ≤ Real.exp (-u / 2) := by
    have := Real.add_one_le_exp (-u / 2); linarith
  have h2 : 1 + u / 2 ≤ Real.exp (u / 2) := by
    have := Real.add_one_le_exp (u / 2); linarith
  have hpos1 : 0 < 1 - u / 2 := by linarith
  have hpos2 : 0 < 1 + u / 2 := by linarith
  have he1 : Real.exp (u / 2) ≤ 1 / (1 - u / 2) := by
    have : Real.exp (u / 2) = (Real.exp (-u / 2))⁻¹ := by rw [neg_div, Real.exp_neg, inv_inv]
    rw [this, one_div]
    exact inv_anti₀ hpos1 h1
  have he2 : Real.exp (-u / 2) ≤ 1 / (1 + u / 2) := by
    rw [neg_div, Real.exp_neg, one_div]
    exact inv_anti₀ hpos2 h2
  have halg : 1 / (1 - u / 2) + 1 / (1 + u / 2) ≤ 2 + u := by
    have hpos3 : 0 < 1 - u ^ 2 / 4 := by nlinarith
    have hsum : 1 / (1 - u / 2) + 1 / (1 + u / 2) = 2 / (1 - u ^ 2 / 4) := by
      rw [div_add_div _ _ hpos1.ne' hpos2.ne']
      congr 1 <;> ring
    rw [hsum, div_le_iff₀ hpos3]
    nlinarith
  linarith

lemma exp_neg_div_sq_le (u : ℝ) (hu : 0 < u) :
    Real.exp (-u) / (1 - Real.exp (-u)) ^ 2 ≤ 1 / u ^ 2 := by
  have h1 : u * Real.exp (-u / 2) ≤ 1 - Real.exp (-u) :=
    mul_exp_neg_half_le_one_sub_exp_neg u hu.le
  have hpos : 0 < u * Real.exp (-u / 2) := by positivity
  have hsq : u ^ 2 * Real.exp (-u) ≤ (1 - Real.exp (-u)) ^ 2 := by
    have := pow_le_pow_left₀ hpos.le h1 2
    rw [mul_pow, ← Real.exp_nat_mul] at this
    rw [show ((2 : ℕ) : ℝ) * (-u / 2) = -u by push_cast; ring] at this
    exact this
  have hden : 0 < 1 - Real.exp (-u) := lt_of_lt_of_le hpos h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma exp_neg_div_sq_ge (u : ℝ) (hu : 0 < u) :
    (1 - u) / u ^ 2 ≤ Real.exp (-u) / (1 - Real.exp (-u)) ^ 2 := by
  have h1 : 1 - Real.exp (-u) ≤ u := one_sub_exp_neg_le u
  have hden : 0 < 1 - Real.exp (-u) := by
    have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu); linarith
  have hsq : (1 - Real.exp (-u)) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hden.le h1 2
  have hexp : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  by_cases h1u : 0 ≤ 1 - u
  · exact div_le_div₀ (Real.exp_pos (-u)).le hexp (pow_pos hden 2) hsq
  · have hneg : (1 - u) / u ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact le_trans hneg (by positivity)

lemma g2_upper (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Real.exp (-u) * (1 + Real.exp (-u)) / (1 - Real.exp (-u)) ^ 3 ≤ (2 + u) / u ^ 3 := by
  have h1 : u * Real.exp (-u / 2) ≤ 1 - Real.exp (-u) :=
    mul_exp_neg_half_le_one_sub_exp_neg u hu0.le
  have hpos : 0 < u * Real.exp (-u / 2) := by positivity
  have hden : 0 < 1 - Real.exp (-u) := lt_of_lt_of_le hpos h1
  have hcub : u ^ 3 * Real.exp (-3 * u / 2) ≤ (1 - Real.exp (-u)) ^ 3 := by
    have := pow_le_pow_left₀ hpos.le h1 3
    rw [mul_pow, ← Real.exp_nat_mul] at this
    rw [show ((3 : ℕ) : ℝ) * (-u / 2) = -3 * u / 2 by push_cast; ring] at this
    exact this
  have hnum : Real.exp (-u) * (1 + Real.exp (-u)) =
      (Real.exp (u / 2) + Real.exp (-u / 2)) * Real.exp (-3 * u / 2) := by
    rw [mul_add, add_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [hnum, div_le_div_iff₀ (pow_pos hden 3) (pow_pos hu0 3)]
  have hexp := exp_half_add_exp_neg_half_le u hu0.le hu1
  have hstep1 : (Real.exp (u / 2) + Real.exp (-u / 2)) * Real.exp (-3 * u / 2) * u ^ 3 ≤
      (2 + u) * (u ^ 3 * Real.exp (-3 * u / 2)) := by
    have : (Real.exp (u / 2) + Real.exp (-u / 2)) * Real.exp (-3 * u / 2) * u ^ 3 =
        (Real.exp (u / 2) + Real.exp (-u / 2)) * (u ^ 3 * Real.exp (-3 * u / 2)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hexp (by positivity)
  have hstep2 : (2 + u) * (u ^ 3 * Real.exp (-3 * u / 2)) ≤ (2 + u) * (1 - Real.exp (-u)) ^ 3 :=
    mul_le_mul_of_nonneg_left hcub (by linarith)
  linarith

lemma g2_lower (u : ℝ) (hu : 0 < u) :
    (2 - 3 * u) / u ^ 3 ≤ Real.exp (-u) * (1 + Real.exp (-u)) / (1 - Real.exp (-u)) ^ 3 := by
  have h1 : 1 - Real.exp (-u) ≤ u := one_sub_exp_neg_le u
  have hden : 0 < 1 - Real.exp (-u) := by
    have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu); linarith
  have hcub : (1 - Real.exp (-u)) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hden.le h1 3
  have hexp1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hexp2 : 1 - 2 * u ≤ Real.exp (-2 * u) := by linarith [Real.add_one_le_exp (-2 * u)]
  have hnum : 2 - 3 * u ≤ Real.exp (-u) * (1 + Real.exp (-u)) := by
    have : Real.exp (-u) * (1 + Real.exp (-u)) = Real.exp (-u) + Real.exp (-2 * u) := by
      rw [mul_add, mul_one, ← Real.exp_add]; ring_nf
    linarith
  by_cases h23 : 0 ≤ 2 - 3 * u
  · exact div_le_div₀ (by positivity) hnum (pow_pos hden 3) hcub
  · have hneg : (2 - 3 * u) / u ^ 3 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact le_trans hneg (by positivity)

lemma g3_upper (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    6 * Real.exp (-u) / (1 - Real.exp (-u)) ^ 4 ≤ 18 / u ^ 4 := by
  have h1 : u * Real.exp (-u / 2) ≤ 1 - Real.exp (-u) :=
    mul_exp_neg_half_le_one_sub_exp_neg u hu0.le
  have hpos : 0 < u * Real.exp (-u / 2) := by positivity
  have hden : 0 < 1 - Real.exp (-u) := lt_of_lt_of_le hpos h1
  have h4 : u ^ 4 * Real.exp (-2 * u) ≤ (1 - Real.exp (-u)) ^ 4 := by
    have := pow_le_pow_left₀ hpos.le h1 4
    rw [mul_pow, ← Real.exp_nat_mul] at this
    rw [show ((4 : ℕ) : ℝ) * (-u / 2) = -2 * u by push_cast; ring] at this
    exact this
  have he1 : Real.exp u ≤ 3 := by
    have := Real.exp_le_exp.mpr hu1
    linarith [Real.exp_one_lt_d9]
  have hmul : Real.exp (-u) = Real.exp u * Real.exp (-2 * u) := by
    rw [← Real.exp_add]; ring_nf
  rw [div_le_div_iff₀ (pow_pos hden 4) (pow_pos hu0 4)]
  calc 6 * Real.exp (-u) * u ^ 4
      = 6 * Real.exp u * (u ^ 4 * Real.exp (-2 * u)) := by rw [hmul]; ring
    _ ≤ 6 * 3 * (u ^ 4 * Real.exp (-2 * u)) := by
        gcongr
    _ = 18 * (u ^ 4 * Real.exp (-2 * u)) := by ring
    _ ≤ 18 * (1 - Real.exp (-u)) ^ 4 := by gcongr

/-! ### Part 5: Geometric power series `∑ k^p * x^k` for `p = 1, 2, 3` -/

lemma tendsto_nat_pow_mul_geom (p : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ p * x ^ n) atTop (nhds 0) := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : n ≠ 0 := by omega
    simp [zero_pow this]
  · have hinv : 1 < x⁻¹ := one_lt_inv₀ hpos |>.mpr hx1
    have h := tendsto_pow_const_div_const_pow_of_one_lt p hinv
    refine h.congr fun n => ?_
    rw [inv_pow, div_inv_eq_mul]

lemma sum_geom_Icc_eq (x : ℝ) (hx : x ≠ 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, x ^ k = x * (1 - x ^ N) / (1 - x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hne : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
    field_simp [hne]
    rw [pow_succ]
    ring

lemma tendsto_sum_geom_Icc (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, x ^ k) atTop (nhds (x / (1 - x))) := by
  have h1 : Tendsto (fun N : ℕ => x * (1 - x ^ N) / (1 - x)) atTop
      (nhds (x * (1 - 0) / (1 - x))) := by
    refine ((tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1)).const_mul x).div_const _
  simp only [sub_zero, mul_one] at h1
  refine h1.congr fun N => (sum_geom_Icc_eq x hx1.ne N).symm

lemma sum_nat_mul_pow_id (x : ℝ) (N : ℕ) :
    (1 - x) * (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * x ^ k) =
      (∑ k ∈ Finset.Icc 1 N, x ^ k) - (N : ℝ) * x ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, mul_add, ih]
    push_cast
    rw [pow_succ x (N + 1)]
    ring

lemma sum_nat_sq_mul_pow_id (x : ℝ) (N : ℕ) :
    (1 - x) * (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 2 * x ^ k) =
      2 * (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * x ^ k) - (∑ k ∈ Finset.Icc 1 N, x ^ k) -
        (N : ℝ) ^ 2 * x ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, Finset.sum_insert hnot, mul_add, ih]
    push_cast
    rw [pow_succ x (N + 1)]
    ring

lemma sum_nat_cube_mul_pow_id (x : ℝ) (N : ℕ) :
    (1 - x) * (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 3 * x ^ k) =
      (∑ k ∈ Finset.Icc 1 N, (3 * (k : ℝ) ^ 2 - 3 * (k : ℝ) + 1) * x ^ k) -
        (N : ℝ) ^ 3 * x ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, mul_add, ih]
    push_cast
    rw [pow_succ x (N + 1)]
    ring

lemma tendsto_sum_nat_mul_pow (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * x ^ k) atTop
      (nhds (x / (1 - x) ^ 2)) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have htail : Tendsto (fun N : ℕ => (N : ℝ) * x ^ (N + 1)) atTop (nhds 0) := by
    have h := (tendsto_nat_pow_mul_geom 1 x hx0 hx1).mul_const x
    simpa [pow_succ, mul_assoc] using h
  have hrhs := (tendsto_sum_geom_Icc x hx0 hx1).sub htail
  have hdiv := hrhs.div_const (1 - x)
  have hlim : (x / (1 - x) - 0) / (1 - x) = x / (1 - x) ^ 2 := by
    field_simp [h1x.ne']; ring
  rw [hlim] at hdiv
  refine hdiv.congr fun N => ?_
  rw [← sum_nat_mul_pow_id, mul_div_cancel_left₀ _ h1x.ne']

lemma sum_nat_mul_pow_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * x ^ k ≤ x / (1 - x) ^ 2 := by
  have hmono : Monotone (fun M : ℕ => ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * x ^ k) := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
      (fun _ _ _ => by positivity)
  exact ge_of_tendsto (tendsto_sum_nat_mul_pow x hx0 hx1)
    (eventually_atTop.mpr ⟨N, fun M hM => hmono hM⟩)

lemma tendsto_sum_nat_sq_mul_pow (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 2 * x ^ k) atTop
      (nhds (x * (1 + x) / (1 - x) ^ 3)) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have htail : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * x ^ (N + 1)) atTop (nhds 0) := by
    have h := (tendsto_nat_pow_mul_geom 2 x hx0 hx1).mul_const x
    simpa [pow_succ, mul_assoc] using h
  have hrhs := (((tendsto_sum_nat_mul_pow x hx0 hx1).const_mul 2).sub
    (tendsto_sum_geom_Icc x hx0 hx1)).sub htail
  have hdiv := hrhs.div_const (1 - x)
  have hlim : (2 * (x / (1 - x) ^ 2) - x / (1 - x) - 0) / (1 - x) =
      x * (1 + x) / (1 - x) ^ 3 := by
    field_simp [h1x.ne']
    ring
  rw [hlim] at hdiv
  refine hdiv.congr fun N => ?_
  rw [← sum_nat_sq_mul_pow_id, mul_div_cancel_left₀ _ h1x.ne']

lemma sum_nat_sq_mul_pow_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 2 * x ^ k ≤ x * (1 + x) / (1 - x) ^ 3 := by
  have hmono : Monotone (fun M : ℕ => ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * x ^ k) := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
      (fun _ _ _ => by positivity)
  exact ge_of_tendsto (tendsto_sum_nat_sq_mul_pow x hx0 hx1)
    (eventually_atTop.mpr ⟨N, fun M hM => hmono hM⟩)

lemma sum_nat_cube_mul_pow_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 3 * x ^ k ≤ 6 * x / (1 - x) ^ 4 := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hid := sum_nat_cube_mul_pow_id x N
  have h1 : (1 - x) * (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 3 * x ^ k) ≤
      3 * (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 2 * x ^ k) := by
    rw [hid]
    have htail : 0 ≤ (N : ℝ) ^ 3 * x ^ (N + 1) := by positivity
    have hsum : ∑ k ∈ Finset.Icc 1 N, (3 * (k : ℝ) ^ 2 - 3 * (k : ℝ) + 1) * x ^ k ≤
        ∑ k ∈ Finset.Icc 1 N, 3 * ((k : ℝ) ^ 2 * x ^ k) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hcoef : 3 * (k : ℝ) ^ 2 - 3 * (k : ℝ) + 1 ≤ 3 * (k : ℝ) ^ 2 := by linarith
      have := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hx0 k)
      linarith
    rw [← Finset.mul_sum] at hsum
    linarith
  have h2 := sum_nat_sq_mul_pow_le x hx0 hx1 N
  have h3 : 3 * (x * (1 + x) / (1 - x) ^ 3) ≤ 6 * x / (1 - x) ^ 3 := by
    rw [show 3 * (x * (1 + x) / (1 - x) ^ 3) = (3 * x * (1 + x)) / (1 - x) ^ 3 by ring]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have h4 : (1 - x) * (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 3 * x ^ k) ≤ 6 * x / (1 - x) ^ 3 := by
    linarith
  rw [le_div_iff₀ (pow_pos h1x 4)]
  calc (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 3 * x ^ k) * (1 - x) ^ 4
      = ((1 - x) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 3 * x ^ k) * (1 - x) ^ 3 := by ring
    _ ≤ (6 * x / (1 - x) ^ 3) * (1 - x) ^ 3 :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = 6 * x := div_mul_cancel₀ _ (pow_pos h1x 3).ne'

/-! ### Part 6: `tau3` triple-sum sandwich and bounds on `S3`, `T3`, `U3` -/

lemma tau3_pos (m : ℕ) (hm : 1 ≤ m) : 1 ≤ tau3 m := by
  have h1 : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩
  have h2 : 1 ∈ (m / 1).divisors := by
    rw [Nat.div_one]
    exact h1
  have hcard : 1 ≤ (m / 1).divisors.card := Finset.one_le_card.mpr ⟨1, h2⟩
  have hle : (m / 1).divisors.card ≤ ∑ d ∈ m.divisors, (m / d).divisors.card :=
    Finset.single_le_sum (f := fun d => (m / d).divisors.card) (fun _ _ => Nat.zero_le _) h1
  exact le_trans hcard hle

lemma card_triple_eq_tau3 (m : ℕ) (hm : 1 ≤ m) :
    ((Finset.Icc 1 m ×ˢ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m)).filter
      (fun t => t.1 * t.2.1 * t.2.2 = m)).card = tau3 m := by
  rw [tau3, ← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun p _ => (p.1, (p.2, (m / p.1) / p.2))) ?_ ?_ ?_
  · intro ⟨d, e⟩ hde
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hde
    rcases hde with ⟨⟨hd, _⟩, ⟨he, hmd0⟩⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hdm : d ≤ m := Nat.le_of_dvd (by omega) hd
    have hmd_pos : 0 < m / d := Nat.pos_of_ne_zero hmd0
    have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos he hmd_pos
    have hem : e ≤ m := le_trans (Nat.le_of_dvd hmd_pos he) (Nat.div_le_self m d)
    have hk_eq : e * ((m / d) / e) = m / d := Nat.mul_div_cancel' he
    have hmul : d * e * ((m / d) / e) = m := by
      rw [mul_assoc, hk_eq, Nat.mul_div_cancel' hd]
    have hk1 : 1 ≤ (m / d) / e :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk_eq; omega
    have hkm : (m / d) / e ≤ m := le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hd1, hdm⟩, ⟨he1, hem⟩, ⟨hk1, hkm⟩⟩, hmul⟩
  · intro ⟨d1, e1⟩ _ ⟨d2, e2⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, _⟩
    rfl
  · intro ⟨i, j, k⟩ hijk
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hijk
    rcases hijk with ⟨⟨⟨hi1, _⟩, ⟨hj1, _⟩, ⟨hk1, _⟩⟩, hmul⟩
    have hi_dvd : i ∣ m := ⟨j * k, by linarith⟩
    have hmi : m / i = j * k := by
      rw [← hmul, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    have hj_dvd : j ∣ m / i := ⟨k, hmi⟩
    have hmk : (m / i) / j = k := by
      rw [hmi, Nat.mul_div_cancel_left _ (by omega)]
    refine ⟨⟨i, j⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Nat.mem_divisors]
      exact ⟨⟨hi_dvd, by omega⟩, ⟨hj_dvd, by rw [hmi]; exact Nat.mul_ne_zero (by omega) (by omega)⟩⟩
    · simp [hmk]

lemma triple_sum_fiberwise (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, f (i * j * k) =
      ∑ m ∈ Finset.Icc 1 (N ^ 3),
        (((Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
          (fun t => t.1 * t.2.1 * t.2.2 = m)).card : ℝ) * f m := by
  have hprod : ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, f (i * j * k) =
      ∑ t ∈ Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N), f (t.1 * t.2.1 * t.2.2) := by
    simp [Finset.sum_product]
  rw [hprod]
  have hmaps : ∀ t ∈ Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N),
      t.1 * t.2.1 * t.2.2 ∈ Finset.Icc 1 (N ^ 3) := by
    intro ⟨i, j, k⟩ h
    simp only [Finset.mem_product, Finset.mem_Icc] at h ⊢
    rcases h with ⟨⟨hi1, hiN⟩, ⟨hj1, hjN⟩, ⟨hk1, hkN⟩⟩
    refine ⟨Nat.mul_pos (Nat.mul_pos hi1 hj1) hk1, ?_⟩
    calc i * j * k ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul hiN hjN) hkN
      _ = N ^ 3 := by ring
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]),
    Finset.sum_const, nsmul_eq_mul]

lemma mul_triple_le {i j k m : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (h : i * j * k = m) :
    i ≤ m ∧ j ≤ m ∧ k ≤ m := by
  have hij : i ≤ i * j := Nat.le_mul_of_pos_right i hj
  have hji : j ≤ i * j := Nat.le_mul_of_pos_left j hi
  have h1 : i ≤ m := by rw [← h]; exact le_trans hij (Nat.le_mul_of_pos_right _ hk)
  have h2 : j ≤ m := by rw [← h]; exact le_trans hji (Nat.le_mul_of_pos_right _ hk)
  have h3 : k ≤ m := by rw [← h]; exact Nat.le_mul_of_pos_left k (Nat.mul_pos hi hj)
  exact ⟨h1, h2, h3⟩

lemma sum_tau3_mul_le_triple (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (tau3 m : ℝ) * f m ≤
      ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, f (i * j * k) := by
  rw [triple_sum_fiberwise]
  have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 (N ^ 3) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    refine ⟨hm.1, ?_⟩
    have hN1 : 1 ≤ N := le_trans hm.1 hm.2
    calc m ≤ N := hm.2
      _ ≤ N * N * N := Nat.le_mul_of_pos_right _ hN1 |> le_trans (Nat.le_mul_of_pos_right _ hN1)
      _ = N ^ 3 := by ring
  calc ∑ m ∈ Finset.Icc 1 N, (tau3 m : ℝ) * f m
      = ∑ m ∈ Finset.Icc 1 N,
          (((Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
            (fun t => t.1 * t.2.1 * t.2.2 = m)).card : ℝ) * f m := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
        congr 2
        rw [← card_triple_eq_tau3 m hm1]
        congr 1
        ext ⟨i, j, k⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        constructor
        · intro ⟨⟨⟨hi1, hiM⟩, ⟨hj1, hjM⟩, ⟨hk1, hkM⟩⟩, hmul⟩
          exact ⟨⟨⟨hi1, le_trans hiM hmN⟩, ⟨hj1, le_trans hjM hmN⟩, ⟨hk1, le_trans hkM hmN⟩⟩, hmul⟩
        · intro ⟨⟨⟨hi1, _⟩, ⟨hj1, _⟩, ⟨hk1, _⟩⟩, hmul⟩
          obtain ⟨h1, h2, h3⟩ := mul_triple_le hi1 hj1 hk1 hmul
          exact ⟨⟨⟨hi1, h1⟩, ⟨hj1, h2⟩, ⟨hk1, h3⟩⟩, hmul⟩
    _ ≤ ∑ m ∈ Finset.Icc 1 (N ^ 3),
          (((Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
            (fun t => t.1 * t.2.1 * t.2.2 = m)).card : ℝ) * f m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => mul_nonneg (Nat.cast_nonneg _) (hf m))

lemma triple_le_sum_tau3_mul (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, f (i * j * k) ≤
      ∑ m ∈ Finset.Icc 1 (N ^ 3), (tau3 m : ℝ) * f m := by
  rw [triple_sum_fiberwise]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  refine mul_le_mul_of_nonneg_right ?_ (hf m)
  rw [← card_triple_eq_tau3 m hm1]
  have hsub : (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
        (fun t => t.1 * t.2.1 * t.2.2 = m) ⊆
      (Finset.Icc 1 m ×ˢ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m)).filter
        (fun t => t.1 * t.2.1 * t.2.2 = m) := by
    intro ⟨i, j, k⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
    rcases h with ⟨⟨⟨hi1, _⟩, ⟨hj1, _⟩, ⟨hk1, _⟩⟩, hmul⟩
    obtain ⟨h1, h2, h3⟩ := mul_triple_le hi1 hj1 hk1 hmul
    exact ⟨⟨⟨hi1, h1⟩, ⟨hj1, h2⟩, ⟨hk1, h3⟩⟩, hmul⟩
  exact_mod_cast Finset.card_le_card hsub

lemma sum_tau3_le_mul_Hsum_sq (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, (tau3 m : ℝ) ≤ (K : ℝ) * (Hsum K) ^ 2 := by
  let f : ℕ → ℝ := fun m => if m ≤ K then 1 else 0
  have hf : ∀ m, 0 ≤ f m := fun m => by dsimp [f]; split_ifs <;> norm_num
  have h1 : ∑ m ∈ Finset.Icc 1 K, (tau3 m : ℝ) = ∑ m ∈ Finset.Icc 1 K, (tau3 m : ℝ) * f m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    simp [f, (Finset.mem_Icc.mp hm).2]
  rw [h1]
  refine le_trans (sum_tau3_mul_le_triple f hf K) ?_
  calc ∑ i ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc 1 K, ∑ k ∈ Finset.Icc 1 K, f (i * j * k)
      ≤ ∑ i ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc 1 K, (K : ℝ) / ((i : ℝ) * (j : ℝ)) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hij : 0 < i * j := by positivity
        have hcnt : ∑ k ∈ Finset.Icc 1 K, f (i * j * k) =
            (((Finset.Icc 1 K).filter (fun k => i * j * k ≤ K)).card : ℝ) := by
          simp [f]
        rw [hcnt]
        have hsub : (Finset.Icc 1 K).filter (fun k => i * j * k ≤ K) ⊆ Finset.Icc 1 (K / (i * j)) := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          exact ⟨hk.1.1, (Nat.le_div_iff_mul_le hij).mpr (by linarith)⟩
        have hcard : ((Finset.Icc 1 K).filter (fun k => i * j * k ≤ K)).card ≤ K / (i * j) :=
          le_trans (Finset.card_le_card hsub) (by simp)
        have hnat : ((K / (i * j) : ℕ) : ℝ) ≤ (K : ℝ) / ((i : ℝ) * (j : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self K (i * j)
        exact le_trans (by exact_mod_cast hcard) hnat
    _ = (K : ℝ) * (Hsum K) ^ 2 := by
        simp only [Hsum, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring

/-! ### Part 7: `S3`, `T3`, `U3`, `F_inf`, `mu_inf` and their asymptotics -/

lemma summable_and_tsum_le_of_Icc_le {g : ℕ → ℝ} (hg0 : g 0 = 0) (hgnn : ∀ m, 0 ≤ g m)
    {B : ℝ} (hB : ∀ N, ∑ m ∈ Finset.Icc 1 N, g m ≤ B) :
    Summable g ∧ ∑' m, g m ≤ B := by
  have hrange : ∀ N, ∑ m ∈ Finset.range N, g m ≤ B := by
    intro N
    cases N with
    | zero =>
      have := hB 0
      simpa using this
    | succ N =>
      have heq : ∑ m ∈ Finset.range (N + 1), g m = ∑ m ∈ Finset.Icc 1 N, g m := by
        rw [Finset.sum_range_succ', hg0, add_zero]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
        · intro a _ b _ h; omega
        · intro b hb; simp only [Finset.mem_Icc] at hb
          exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; rfl
      rw [heq]
      exact hB N
  have hsum : Summable g := summable_of_sum_range_le hgnn hrange
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hrange⟩

noncomputable def S3 (a : ℝ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) * (tau3 m : ℝ) * Real.exp (-a * (m : ℝ))

noncomputable def T3 (a : ℝ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) ^ 2 * (tau3 m : ℝ) * Real.exp (-a * (m : ℝ))

noncomputable def U3 (a : ℝ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) ^ 3 * (tau3 m : ℝ) * Real.exp (-a * (m : ℝ))

lemma S2_upper_small (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * (Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 2) ≤
      (1 / b ^ 2) * (Real.log (1 / b) + 5) := by
  set M := Nat.floor (1 / b)
  have hM1 : 1 ≤ M := Nat.le_floor (by rw [Nat.cast_one, one_le_div hb0]; exact hb1)
  have hM_le : (M : ℝ) ≤ 1 / b := Nat.floor_le (by positivity)
  have hsplit : ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * (Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 2) ≤
      (∑ j ∈ Finset.Icc 1 M, 1 / (b ^ 2 * (j : ℝ))) +
      (∑ j ∈ Finset.Icc 1 N, 4 * (j : ℝ) * Real.exp (-b * j)) := by
    have hsub : Finset.Icc 1 N =
        ((Finset.Icc 1 N).filter (fun j => j ≤ M)) ∪
        ((Finset.Icc 1 N).filter (fun j => ¬ j ≤ M)) := (Finset.filter_union_filter_not_eq _ _).symm
    conv_lhs => rw [hsub]
    rw [Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
    refine add_le_add ?_ ?_
    · calc ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j ≤ M),
              (j : ℝ) * (Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 2)
          ≤ ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j ≤ M), 1 / (b ^ 2 * (j : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
            have hbj : 0 < b * (j : ℝ) := by positivity
            have h := exp_neg_div_sq_le (b * (j : ℝ)) hbj
            rw [show -(b * (j : ℝ)) = -b * (j : ℝ) by ring] at h
            calc (j : ℝ) * (Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 2)
                ≤ (j : ℝ) * (1 / (b * (j : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
              _ = 1 / (b ^ 2 * (j : ℝ)) := by
                  have hjpos : (0 : ℝ) < j := by positivity
                  field_simp [hb0.ne', hjpos.ne']
        _ ≤ ∑ j ∈ Finset.Icc 1 M, 1 / (b ^ 2 * (j : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
            exact ⟨hj.1.1, hj.2⟩
    · calc ∑ j ∈ (Finset.Icc 1 N).filter (fun j => ¬ j ≤ M),
              (j : ℝ) * (Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 2)
          ≤ ∑ j ∈ (Finset.Icc 1 N).filter (fun j => ¬ j ≤ M), 4 * (j : ℝ) * Real.exp (-b * j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjgt : M + 1 ≤ j := by have := (Finset.mem_filter.mp hj).2; omega
            have hbj1 : 1 ≤ b * (j : ℝ) := by
              have hlt : 1 / b < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / b)
              have hjr : (M : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjgt
              have : 1 / b ≤ (j : ℝ) := le_trans hlt.le hjr
              rwa [div_le_iff₀ hb0, mul_comm] at this
            have hden := one_half_le_one_sub_exp_neg (b * (j : ℝ)) hbj1
            rw [show -(b * (j : ℝ)) = -b * (j : ℝ) by ring] at hden
            have hsq : (1 / 4 : ℝ) ≤ (1 - Real.exp (-b * j)) ^ 2 := by nlinarith
            have hinv : 1 / (1 - Real.exp (-b * j)) ^ 2 ≤ 4 := by
              rw [div_le_iff₀ (by linarith)]; linarith
            calc (j : ℝ) * (Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 2)
                = (j : ℝ) * Real.exp (-b * j) * (1 / (1 - Real.exp (-b * j)) ^ 2) := by ring
              _ ≤ (j : ℝ) * Real.exp (-b * j) * 4 :=
                  mul_le_mul_of_nonneg_left hinv (by positivity)
              _ = 4 * (j : ℝ) * Real.exp (-b * j) := by ring
        _ ≤ ∑ j ∈ Finset.Icc 1 N, 4 * (j : ℝ) * Real.exp (-b * j) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
  have hterm1 : ∑ j ∈ Finset.Icc 1 M, 1 / (b ^ 2 * (j : ℝ)) ≤
      (1 / b ^ 2) * (Real.log (1 / b) + 1) := by
    have heq : ∑ j ∈ Finset.Icc 1 M, 1 / (b ^ 2 * (j : ℝ)) = (1 / b ^ 2) * Hsum M := by
      simp only [Hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hH := Hsum_le_log_add_one M hM1
    have hlog : Real.log (M : ℝ) ≤ Real.log (1 / b) :=
      Real.log_le_log (by positivity) hM_le
    linarith
  have hterm2 : ∑ j ∈ Finset.Icc 1 N, 4 * (j : ℝ) * Real.exp (-b * j) ≤ 4 / b ^ 2 := by
    have heq : ∑ j ∈ Finset.Icc 1 N, 4 * (j : ℝ) * Real.exp (-b * j) =
        4 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * (Real.exp (-b)) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [heq]
    have hgeom := sum_nat_mul_pow_le (Real.exp (-b)) (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb0)) N
    have hbd := exp_neg_div_sq_le b hb0
    linarith [show 4 * (1 / b ^ 2) = 4 / b ^ 2 by ring]
  linarith [show (1 / b ^ 2) * (Real.log (1 / b) + 1) + 4 / b ^ 2 =
      (1 / b ^ 2) * (Real.log (1 / b) + 5) by ring]

lemma S2_upper_large (b : ℝ) (hb1 : 1 ≤ b) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * (Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 2) ≤
      16 * Real.exp (-b) := by
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  calc ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * (Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 2)
      ≤ ∑ j ∈ Finset.Icc 1 N, 4 * (j : ℝ) * Real.exp (-b * j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have hbj1 : 1 ≤ b * (j : ℝ) := by nlinarith
        have hden := one_half_le_one_sub_exp_neg (b * (j : ℝ)) hbj1
        rw [show -(b * (j : ℝ)) = -b * (j : ℝ) by ring] at hden
        have hinv : 1 / (1 - Real.exp (-b * j)) ^ 2 ≤ 4 := by
          rw [div_le_iff₀ (by nlinarith)]; nlinarith
        calc (j : ℝ) * (Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 2)
            = (j : ℝ) * Real.exp (-b * j) * (1 / (1 - Real.exp (-b * j)) ^ 2) := by ring
          _ ≤ (j : ℝ) * Real.exp (-b * j) * 4 := mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = 4 * (j : ℝ) * Real.exp (-b * j) := by ring
    _ = 4 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * (Real.exp (-b)) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ 4 * (Real.exp (-b) / (1 - Real.exp (-b)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact sum_nat_mul_pow_le (Real.exp (-b)) (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb0)) N
    _ ≤ 16 * Real.exp (-b) := by
        have hden := one_half_le_one_sub_exp_neg b hb1
        have hinv : 1 / (1 - Real.exp (-b)) ^ 2 ≤ 4 := by
          rw [div_le_iff₀ (by nlinarith)]; nlinarith
        have : Real.exp (-b) / (1 - Real.exp (-b)) ^ 2 =
            Real.exp (-b) * (1 / (1 - Real.exp (-b)) ^ 2) := by ring
        rw [this]
        nlinarith [Real.exp_pos (-b)]

lemma S3_summable_and_upper (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Summable (fun m : ℕ => (m : ℝ) * (tau3 m : ℝ) * Real.exp (-a * (m : ℝ))) ∧
      S3 a ≤ (1 / a ^ 2) * ((1 / 2 : ℝ) * (Real.log (1 / a)) ^ 2 + 6 * Real.log (1 / a) + 22) := by
  refine summable_and_tsum_le_of_Icc_le (by simp) (fun m => by positivity) fun N => ?_
  have hf : ∀ m : ℕ, 0 ≤ (m : ℝ) * Real.exp (-a * (m : ℝ)) := fun m => by positivity
  have hrew : ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * (tau3 m : ℝ) * Real.exp (-a * (m : ℝ)) =
      ∑ m ∈ Finset.Icc 1 N, (tau3 m : ℝ) * ((m : ℝ) * Real.exp (-a * (m : ℝ))) :=
    Finset.sum_congr rfl fun m _ => by ring
  rw [hrew]
  refine le_trans (sum_tau3_mul_le_triple (fun m => (m : ℝ) * Real.exp (-a * (m : ℝ))) hf N) ?_
  have hinner : ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        ((i * j * k : ℕ) : ℝ) * Real.exp (-a * ((i * j * k : ℕ) : ℝ)) ≤
      ∑ i ∈ Finset.Icc 1 N, (i : ℝ) *
        (∑ j ∈ Finset.Icc 1 N, (j : ℝ) * (Real.exp (-a * i * j) / (1 - Real.exp (-a * i * j)) ^ 2)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have haij : 0 < a * (i : ℝ) * (j : ℝ) := by positivity
    have heq : ∑ k ∈ Finset.Icc 1 N, ((i * j * k : ℕ) : ℝ) * Real.exp (-a * ((i * j * k : ℕ) : ℝ)) =
        (i : ℝ) * ((j : ℝ) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (Real.exp (-a * (i : ℝ) * (j : ℝ))) ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    rw [heq]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    exact sum_nat_mul_pow_le (Real.exp (-a * i * j)) (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith)) N
  refine le_trans hinner ?_
  set M := Nat.floor (1 / a)
  have hM1 : 1 ≤ M := Nat.le_floor (by rw [Nat.cast_one, one_le_div ha0]; exact ha1)
  have hM_le : (M : ℝ) ≤ 1 / a := Nat.floor_le (by positivity)
  have hM_lt : 1 / a < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / a)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun i => i ≤ M)]
  have hpart1 : ∑ i ∈ (Finset.Icc 1 N).filter (fun i => i ≤ M), (i : ℝ) *
        (∑ j ∈ Finset.Icc 1 N, (j : ℝ) * (Real.exp (-a * i * j) / (1 - Real.exp (-a * i * j)) ^ 2)) ≤
      (1 / a ^ 2) * ((1 / 2 : ℝ) * (Real.log (1 / a)) ^ 2 + 6 * Real.log (1 / a) + 6) := by
    calc ∑ i ∈ (Finset.Icc 1 N).filter (fun i => i ≤ M), (i : ℝ) *
            (∑ j ∈ Finset.Icc 1 N, (j : ℝ) * (Real.exp (-a * i * j) / (1 - Real.exp (-a * i * j)) ^ 2))
        ≤ ∑ i ∈ (Finset.Icc 1 N).filter (fun i => i ≤ M),
            (1 / (a ^ 2 * (i : ℝ))) * (Real.log (1 / a) - Real.log (i : ℝ) + 5) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
          have hiM : i ≤ M := (Finset.mem_filter.mp hi).2
          have hai0 : 0 < a * (i : ℝ) := by positivity
          have hai1 : a * (i : ℝ) ≤ 1 := by
            have : (i : ℝ) ≤ 1 / a := le_trans (by exact_mod_cast hiM) hM_le
            rwa [le_div_iff₀ ha0, mul_comm] at this
          have hS2 := S2_upper_small (a * (i : ℝ)) hai0 hai1 N
          have hlog : Real.log (1 / (a * (i : ℝ))) = Real.log (1 / a) - Real.log (i : ℝ) := by
            rw [show 1 / (a * (i : ℝ)) = (1 / a) / (i : ℝ) by ring,
              Real.log_div (by positivity) (by positivity)]
          have hrew2 : ∀ j : ℕ, -a * (i : ℝ) * (j : ℝ) = -(a * (i : ℝ)) * (j : ℝ) := fun _ => by ring
          simp_rw [hrew2]
          calc (i : ℝ) * (∑ j ∈ Finset.Icc 1 N, (j : ℝ) *
                  (Real.exp (-(a * (i : ℝ)) * j) / (1 - Real.exp (-(a * (i : ℝ)) * j)) ^ 2))
              ≤ (i : ℝ) * ((1 / (a * (i : ℝ)) ^ 2) * (Real.log (1 / (a * (i : ℝ))) + 5)) :=
                mul_le_mul_of_nonneg_left hS2 (by positivity)
            _ = (1 / (a ^ 2 * (i : ℝ))) * (Real.log (1 / a) - Real.log (i : ℝ) + 5) := by
                rw [hlog]
                have hipos : (0 : ℝ) < i := by positivity
                field_simp [ha0.ne', hipos.ne']
      _ ≤ ∑ i ∈ Finset.Icc 1 M,
            (1 / (a ^ 2 * (i : ℝ))) * (Real.log (1 / a) - Real.log (i : ℝ) + 5) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ => ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; exact ⟨hi.1.1, hi.2⟩
          · have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
            have hiM : i ≤ M := (Finset.mem_Icc.mp hi).2
            have hlog : Real.log (i : ℝ) ≤ Real.log (1 / a) :=
              Real.log_le_log (by positivity) (le_trans (by exact_mod_cast hiM) hM_le)
            exact mul_nonneg (by positivity) (by linarith)
      _ = (1 / a ^ 2) * ((Real.log (1 / a) + 5) * Hsum M - Lsum M) := by
          simp only [Hsum, Lsum, mul_sub, Finset.mul_sum]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (1 / a ^ 2) * ((1 / 2 : ℝ) * (Real.log (1 / a)) ^ 2 + 6 * Real.log (1 / a) + 6) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hH := Hsum_le_log_add_one M hM1
          have hL := Lsum_ge M hM1
          have hlog_lo : Real.log (M : ℝ) ≤ Real.log (1 / a) :=
            Real.log_le_log (by positivity) hM_le
          have hlog_hi : Real.log (1 / a) ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_one]
            exact Real.log_le_log (by positivity) hM_lt.le
          have hlog0 : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [one_le_div ha0]; exact ha1)
          nlinarith
  have hpart2 : ∑ i ∈ (Finset.Icc 1 N).filter (fun i => ¬ i ≤ M), (i : ℝ) *
        (∑ j ∈ Finset.Icc 1 N, (j : ℝ) * (Real.exp (-a * i * j) / (1 - Real.exp (-a * i * j)) ^ 2)) ≤
      16 / a ^ 2 := by
    calc ∑ i ∈ (Finset.Icc 1 N).filter (fun i => ¬ i ≤ M), (i : ℝ) *
            (∑ j ∈ Finset.Icc 1 N, (j : ℝ) * (Real.exp (-a * i * j) / (1 - Real.exp (-a * i * j)) ^ 2))
        ≤ ∑ i ∈ (Finset.Icc 1 N).filter (fun i => ¬ i ≤ M), 16 * (i : ℝ) * Real.exp (-a * (i : ℝ)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have higt : M + 1 ≤ i := by have := (Finset.mem_filter.mp hi).2; omega
          have hai1 : 1 ≤ a * (i : ℝ) := by
            have hir : (M : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast higt
            have : 1 / a ≤ (i : ℝ) := le_trans hM_lt.le hir
            rwa [div_le_iff₀ ha0, mul_comm] at this
          have hS2 := S2_upper_large (a * (i : ℝ)) hai1 N
          have hrew2 : ∀ j : ℕ, -a * (i : ℝ) * (j : ℝ) = -(a * (i : ℝ)) * (j : ℝ) := fun _ => by ring
          simp_rw [hrew2]
          have hmul := mul_le_mul_of_nonneg_left hS2 (by positivity : (0 : ℝ) ≤ i)
          linarith [show (i : ℝ) * (16 * Real.exp (-(a * (i : ℝ)))) = 16 * (i : ℝ) * Real.exp (-a * (i : ℝ)) by ring_nf]
      _ ≤ ∑ i ∈ Finset.Icc 1 N, 16 * (i : ℝ) * Real.exp (-a * (i : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = 16 * ∑ i ∈ Finset.Icc 1 N, (i : ℝ) * (Real.exp (-a)) ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ 16 * (Real.exp (-a) / (1 - Real.exp (-a)) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (sum_nat_mul_pow_le (Real.exp (-a)) (Real.exp_pos _).le
              (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha0)) N) (by norm_num)
      _ ≤ 16 / a ^ 2 := by
          have := exp_neg_div_sq_le a ha0
          linarith [show 16 * (1 / a ^ 2) = 16 / a ^ 2 by ring]
  linarith [show (1 / a ^ 2) * ((1 / 2 : ℝ) * (Real.log (1 / a)) ^ 2 + 6 * Real.log (1 / a) + 6) +
      16 / a ^ 2 = (1 / a ^ 2) * ((1 / 2 : ℝ) * (Real.log (1 / a)) ^ 2 + 6 * Real.log (1 / a) + 22) by ring]

lemma S3_summable (a : ℝ) (ha0 : 0 < a) :
    Summable (fun m : ℕ => (m : ℝ) * (tau3 m : ℝ) * Real.exp (-a * (m : ℝ))) := by
  by_cases ha1 : a ≤ 1
  · exact (S3_summable_and_upper a ha0 ha1).1
  · refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      (S3_summable_and_upper 1 zero_lt_one le_rfl).1
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith

lemma S3_lower (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (1 / a ^ 2) * ((1 / 2 : ℝ) * (Real.log (1 / a)) ^ 2 - Real.log (1 / a) - 2) ≤ S3 a := by
  set M := Nat.floor (1 / a)
  have hM1 : 1 ≤ M := Nat.le_floor (by rw [Nat.cast_one, one_le_div ha0]; exact ha1)
  have hM_le : (M : ℝ) ≤ 1 / a := Nat.floor_le (by positivity)
  have hM_lt : 1 / a < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / a)
  have hsum := S3_summable a ha0
  have hsub_le : ∀ N, M ≤ N →
      ∑ i ∈ Finset.Icc 1 M, (i : ℝ) *
        (∑ j ∈ Finset.Icc 1 (Nat.floor (1 / (a * i))), (j : ℝ) *
          (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (Real.exp (-a * i * j)) ^ k)) ≤ S3 a := by
    intro N hMN
    have h1 : ∑ i ∈ Finset.Icc 1 M, (i : ℝ) *
        (∑ j ∈ Finset.Icc 1 (Nat.floor (1 / (a * i))), (j : ℝ) *
          (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (Real.exp (-a * i * j)) ^ k)) ≤
        ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
          ((i * j * k : ℕ) : ℝ) * Real.exp (-a * ((i * j * k : ℕ) : ℝ)) := by
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMN)
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
      refine Finset.sum_le_sum fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hfl : Nat.floor (1 / (a * (i : ℝ))) ≤ N := by
        have hle1 : 1 / (a * (i : ℝ)) ≤ 1 / a :=
          div_le_div_of_nonneg_left zero_le_one ha0 (by nlinarith [show (1 : ℝ) ≤ i by exact_mod_cast hi1])
        exact le_trans (Nat.floor_mono hle1) hMN
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hfl)
        (fun _ _ _ => mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => by positivity)))) ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    have h2 := triple_le_sum_tau3_mul (fun m => (m : ℝ) * Real.exp (-a * (m : ℝ)))
      (fun _ => by positivity) N
    have h3 : ∑ m ∈ Finset.Icc 1 (N ^ 3), (tau3 m : ℝ) * ((m : ℝ) * Real.exp (-a * (m : ℝ))) =
        ∑ m ∈ Finset.Icc 1 (N ^ 3), (m : ℝ) * (tau3 m : ℝ) * Real.exp (-a * (m : ℝ)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    have h4 : ∑ m ∈ Finset.Icc 1 (N ^ 3), (m : ℝ) * (tau3 m : ℝ) * Real.exp (-a * (m : ℝ)) ≤ S3 a :=
      hsum.sum_le_tsum (Finset.Icc 1 (N ^ 3)) (fun _ _ => by positivity)
    linarith
  have htend : Tendsto (fun N : ℕ => ∑ i ∈ Finset.Icc 1 M, (i : ℝ) *
        (∑ j ∈ Finset.Icc 1 (Nat.floor (1 / (a * i))), (j : ℝ) *
          (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (Real.exp (-a * i * j)) ^ k)))
      atTop
      (nhds (∑ i ∈ Finset.Icc 1 M, (i : ℝ) *
        (∑ j ∈ Finset.Icc 1 (Nat.floor (1 / (a * i))), (j : ℝ) *
          (Real.exp (-a * i * j) / (1 - Real.exp (-a * i * j)) ^ 2)))) := by
    refine tendsto_finsetSum _ fun i hi => Tendsto.const_mul _ ?_
    refine tendsto_finsetSum _ fun j hj => Tendsto.const_mul _ ?_
    have hi1 : (0 : ℝ) < (i : ℝ) := by have := (Finset.mem_Icc.mp hi).1; positivity
    have hj1 : (0 : ℝ) < (j : ℝ) := by have := (Finset.mem_Icc.mp hj).1; positivity
    have hpos : 0 < a * (i : ℝ) * (j : ℝ) := by positivity
    exact tendsto_sum_nat_mul_pow (Real.exp (-a * i * j)) (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))
  have hlim_le : ∑ i ∈ Finset.Icc 1 M, (i : ℝ) *
        (∑ j ∈ Finset.Icc 1 (Nat.floor (1 / (a * i))), (j : ℝ) *
          (Real.exp (-a * i * j) / (1 - Real.exp (-a * i * j)) ^ 2)) ≤ S3 a :=
    le_of_tendsto htend (eventually_atTop.mpr ⟨M, hsub_le⟩)
  refine le_trans ?_ hlim_le
  have hinner_lo : ∀ i ∈ Finset.Icc 1 M,
      (1 / (a ^ 2 * (i : ℝ))) * (Real.log (1 / a) - Real.log (i : ℝ) - 1) ≤
      (i : ℝ) * (∑ j ∈ Finset.Icc 1 (Nat.floor (1 / (a * i))), (j : ℝ) *
        (Real.exp (-a * i * j) / (1 - Real.exp (-a * i * j)) ^ 2)) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hiM : i ≤ M := (Finset.mem_Icc.mp hi).2
    set b := a * (i : ℝ)
    have hb0 : 0 < b := by positivity
    have hb1 : b ≤ 1 := by
      have : (i : ℝ) ≤ 1 / a := le_trans (by exact_mod_cast hiM) hM_le
      rwa [le_div_iff₀ ha0, mul_comm] at this
    set Mj := Nat.floor (1 / b)
    have hMj_le : (Mj : ℝ) ≤ 1 / b := Nat.floor_le (by positivity)
    have hMj_lt : 1 / b < (Mj : ℝ) + 1 := Nat.lt_floor_add_one (1 / b)
    have h1 : (1 / b ^ 2) * (Real.log (1 / b) - 1) ≤
        ∑ j ∈ Finset.Icc 1 Mj, (j : ℝ) * (Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 2) := by
      have hterm : ∑ j ∈ Finset.Icc 1 Mj, (1 / (b ^ 2 * (j : ℝ)) - 1 / b) ≤
          ∑ j ∈ Finset.Icc 1 Mj, (j : ℝ) * (Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hbj : 0 < b * (j : ℝ) := by positivity
        have hge := exp_neg_div_sq_ge (b * (j : ℝ)) hbj
        rw [show -(b * (j : ℝ)) = -b * (j : ℝ) by ring] at hge
        have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ j)
        have hrew : (j : ℝ) * ((1 - b * (j : ℝ)) / (b * (j : ℝ)) ^ 2) =
            1 / (b ^ 2 * (j : ℝ)) - 1 / b := by
          have hjpos : (0 : ℝ) < j := by positivity
          field_simp [hb0.ne', hjpos.ne']
        linarith
      refine le_trans ?_ hterm
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hH : ∑ j ∈ Finset.Icc 1 Mj, 1 / (b ^ 2 * (j : ℝ)) = (1 / b ^ 2) * Hsum Mj := by
        simp only [Hsum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hH]
      have hlogH : Real.log (1 / b) ≤ Hsum Mj := by
        have := log_add_one_le_Hsum Mj
        rw [Nat.cast_add, Nat.cast_one] at this
        exact le_trans (Real.log_le_log (by positivity) hMj_lt.le) this
      have hcard : ((Mj + 1 - 1 : ℕ) : ℝ) = (Mj : ℝ) := by simp
      rw [hcard]
      have hMj_bd : (Mj : ℝ) * (1 / b) ≤ 1 / b ^ 2 := by
        have := mul_le_mul_of_nonneg_right hMj_le (by positivity : (0 : ℝ) ≤ 1 / b)
        linarith [show (1 / b) * (1 / b) = 1 / b ^ 2 by ring]
      have : (1 / b ^ 2) * Real.log (1 / b) ≤ (1 / b ^ 2) * Hsum Mj :=
        mul_le_mul_of_nonneg_left hlogH (by positivity)
      linarith [show (1 / b ^ 2) * (Real.log (1 / b) - 1) =
        (1 / b ^ 2) * Real.log (1 / b) - 1 / b ^ 2 by ring]
    have hlog : Real.log (1 / b) = Real.log (1 / a) - Real.log (i : ℝ) := by
      rw [show 1 / b = (1 / a) / (i : ℝ) by dsimp [b]; ring,
        Real.log_div (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ i)
    have hrew_l : (i : ℝ) * ((1 / b ^ 2) * (Real.log (1 / b) - 1)) =
        (1 / (a ^ 2 * (i : ℝ))) * (Real.log (1 / a) - Real.log (i : ℝ) - 1) := by
      rw [hlog]; dsimp [b]
      have hipos : (0 : ℝ) < i := by positivity
      field_simp [ha0.ne', hipos.ne']
    have hrew_r : ∀ j : ℕ, -b * (j : ℝ) = -a * (i : ℝ) * (j : ℝ) := fun _ => by dsimp [b]; ring
    simp_rw [hrew_r] at hmul
    linarith
  calc (1 / a ^ 2) * ((1 / 2 : ℝ) * (Real.log (1 / a)) ^ 2 - Real.log (1 / a) - 2)
      ≤ (1 / a ^ 2) * ((Real.log (1 / a) - 1) * Hsum M - Lsum M) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hH_lo : Real.log (1 / a) ≤ Hsum M := by
          have := log_add_one_le_Hsum M
          rw [Nat.cast_add, Nat.cast_one] at this
          exact le_trans (Real.log_le_log (by positivity) hM_lt.le) this
        have hH_hi : Hsum M ≤ Real.log (1 / a) + 1 := by
          have := Hsum_le_log_add_one M hM1
          have := Real.log_le_log (by positivity) hM_le
          linarith
        have hL_hi : Lsum M ≤ (1 / 2 : ℝ) * (Real.log (1 / a)) ^ 2 + 1 / 2 := by
          have hL := Lsum_le M hM1
          have hlog_lo : Real.log (M : ℝ) ≤ Real.log (1 / a) :=
            Real.log_le_log (by positivity) hM_le
          have hlogM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
          nlinarith
        have hlog0 : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [one_le_div ha0]; exact ha1)
        nlinarith
    _ = ∑ i ∈ Finset.Icc 1 M, (1 / (a ^ 2 * (i : ℝ))) * (Real.log (1 / a) - Real.log (i : ℝ) - 1) := by
        simp only [Hsum, Lsum, mul_sub, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ Finset.Icc 1 M, (i : ℝ) *
          (∑ j ∈ Finset.Icc 1 (Nat.floor (1 / (a * i))), (j : ℝ) *
            (Real.exp (-a * i * j) / (1 - Real.exp (-a * i * j)) ^ 2)) :=
        Finset.sum_le_sum hinner_lo

/-! ### Part 7b: `T3`, `U3`, `F_inf`, and `mu_inf` asymptotics -/

lemma T2_upper_small (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2 *
        (Real.exp (-b * j) * (1 + Real.exp (-b * j)) / (1 - Real.exp (-b * j)) ^ 3) ≤
      (1 / b ^ 3) * (2 * Real.log (1 / b) + 51) := by
  set M := Nat.floor (1 / b)
  have hM1 : 1 ≤ M := Nat.le_floor (by rw [Nat.cast_one, one_le_div hb0]; exact hb1)
  have hM_le : (M : ℝ) ≤ 1 / b := Nat.floor_le (by positivity)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun j => j ≤ M)]
  have h1 : ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j ≤ M), (j : ℝ) ^ 2 *
        (Real.exp (-b * j) * (1 + Real.exp (-b * j)) / (1 - Real.exp (-b * j)) ^ 3) ≤
      (1 / b ^ 3) * (2 * Real.log (1 / b) + 3) := by
    calc ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j ≤ M), (j : ℝ) ^ 2 *
            (Real.exp (-b * j) * (1 + Real.exp (-b * j)) / (1 - Real.exp (-b * j)) ^ 3)
        ≤ ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j ≤ M), (2 / (b ^ 3 * (j : ℝ)) + 1 / b ^ 2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
          have hjM : j ≤ M := (Finset.mem_filter.mp hj).2
          have hbj0 : 0 < b * (j : ℝ) := by positivity
          have hbj1 : b * (j : ℝ) ≤ 1 := by
            have : (j : ℝ) ≤ 1 / b := le_trans (by exact_mod_cast hjM) hM_le
            rwa [le_div_iff₀ hb0, mul_comm] at this
          have hg := g2_upper (b * (j : ℝ)) hbj0 hbj1
          rw [show -(b * (j : ℝ)) = -b * (j : ℝ) by ring] at hg
          calc (j : ℝ) ^ 2 * (Real.exp (-b * j) * (1 + Real.exp (-b * j)) / (1 - Real.exp (-b * j)) ^ 3)
              ≤ (j : ℝ) ^ 2 * ((2 + b * (j : ℝ)) / (b * (j : ℝ)) ^ 3) :=
                mul_le_mul_of_nonneg_left hg (by positivity)
            _ = 2 / (b ^ 3 * (j : ℝ)) + 1 / b ^ 2 := by
                have hjpos : (0 : ℝ) < j := by positivity
                field_simp [hb0.ne', hjpos.ne']
      _ ≤ ∑ j ∈ Finset.Icc 1 M, (2 / (b ^ 3 * (j : ℝ)) + 1 / b ^ 2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; exact ⟨hj.1.1, hj.2⟩
      _ = (2 / b ^ 3) * Hsum M + (M : ℝ) * (1 / b ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : ((M + 1 - 1 : ℕ) : ℝ) = (M : ℝ) := by simp
          rw [hcard]
          congr 1
          simp only [Hsum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (1 / b ^ 3) * (2 * Real.log (1 / b) + 3) := by
          have hH := Hsum_le_log_add_one M hM1
          have hlog : Real.log (M : ℝ) ≤ Real.log (1 / b) := Real.log_le_log (by positivity) hM_le
          have hMbd : (M : ℝ) * (1 / b ^ 2) ≤ 1 / b ^ 3 := by
            have := mul_le_mul_of_nonneg_right hM_le (by positivity : (0 : ℝ) ≤ 1 / b ^ 2)
            linarith [show (1 / b) * (1 / b ^ 2) = 1 / b ^ 3 by ring]
          have hHbd : (2 / b ^ 3) * Hsum M ≤ (2 / b ^ 3) * (Real.log (1 / b) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith [show (2 / b ^ 3) * (Real.log (1 / b) + 1) + 1 / b ^ 3 =
            (1 / b ^ 3) * (2 * Real.log (1 / b) + 3) by ring]
  have h2 : ∑ j ∈ (Finset.Icc 1 N).filter (fun j => ¬ j ≤ M), (j : ℝ) ^ 2 *
        (Real.exp (-b * j) * (1 + Real.exp (-b * j)) / (1 - Real.exp (-b * j)) ^ 3) ≤
      48 / b ^ 3 := by
    calc ∑ j ∈ (Finset.Icc 1 N).filter (fun j => ¬ j ≤ M), (j : ℝ) ^ 2 *
            (Real.exp (-b * j) * (1 + Real.exp (-b * j)) / (1 - Real.exp (-b * j)) ^ 3)
        ≤ ∑ j ∈ (Finset.Icc 1 N).filter (fun j => ¬ j ≤ M), 16 * (j : ℝ) ^ 2 * Real.exp (-b * j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjgt : M + 1 ≤ j := by have := (Finset.mem_filter.mp hj).2; omega
          have hbj1 : 1 ≤ b * (j : ℝ) := by
            have hlt : 1 / b < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / b)
            have hjr : (M : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjgt
            have : 1 / b ≤ (j : ℝ) := le_trans hlt.le hjr
            rwa [div_le_iff₀ hb0, mul_comm] at this
          have hden := one_half_le_one_sub_exp_neg (b * (j : ℝ)) hbj1
          rw [show -(b * (j : ℝ)) = -b * (j : ℝ) by ring] at hden
          have hnum : 1 + Real.exp (-b * j) ≤ 2 := by
            have : Real.exp (-b * j) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
            linarith
          have hcub : (1 / 8 : ℝ) ≤ (1 - Real.exp (-b * j)) ^ 3 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hden 3
            linarith [show ((1 / 2 : ℝ) ^ 3) = 1 / 8 by norm_num]
          have hfrac : (1 + Real.exp (-b * j)) / (1 - Real.exp (-b * j)) ^ 3 ≤ 16 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          calc (j : ℝ) ^ 2 * (Real.exp (-b * j) * (1 + Real.exp (-b * j)) / (1 - Real.exp (-b * j)) ^ 3)
              = (j : ℝ) ^ 2 * Real.exp (-b * j) * ((1 + Real.exp (-b * j)) / (1 - Real.exp (-b * j)) ^ 3) := by ring
            _ ≤ (j : ℝ) ^ 2 * Real.exp (-b * j) * 16 := mul_le_mul_of_nonneg_left hfrac (by positivity)
            _ = 16 * (j : ℝ) ^ 2 * Real.exp (-b * j) := by ring
      _ ≤ ∑ j ∈ Finset.Icc 1 N, 16 * (j : ℝ) ^ 2 * Real.exp (-b * j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = 16 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2 * (Real.exp (-b)) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ 16 * (Real.exp (-b) * (1 + Real.exp (-b)) / (1 - Real.exp (-b)) ^ 3) :=
          mul_le_mul_of_nonneg_left
            (sum_nat_sq_mul_pow_le (Real.exp (-b)) (Real.exp_pos _).le
              (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb0)) N) (by norm_num)
      _ ≤ 16 * ((2 + b) / b ^ 3) := mul_le_mul_of_nonneg_left (g2_upper b hb0 hb1) (by norm_num)
      _ ≤ 48 / b ^ 3 := by
          have : (2 + b) / b ^ 3 ≤ 3 / b ^ 3 := div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith [show 16 * (3 / b ^ 3) = 48 / b ^ 3 by ring]
  linarith [show (1 / b ^ 3) * (2 * Real.log (1 / b) + 3) + 48 / b ^ 3 =
    (1 / b ^ 3) * (2 * Real.log (1 / b) + 51) by ring]

lemma T2_upper_large (b : ℝ) (hb1 : 1 ≤ b) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2 *
        (Real.exp (-b * j) * (1 + Real.exp (-b * j)) / (1 - Real.exp (-b * j)) ^ 3) ≤
      256 * Real.exp (-b) := by
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  calc ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2 *
          (Real.exp (-b * j) * (1 + Real.exp (-b * j)) / (1 - Real.exp (-b * j)) ^ 3)
      ≤ ∑ j ∈ Finset.Icc 1 N, 16 * (j : ℝ) ^ 2 * Real.exp (-b * j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have hbj1 : 1 ≤ b * (j : ℝ) := by nlinarith
        have hden := one_half_le_one_sub_exp_neg (b * (j : ℝ)) hbj1
        rw [show -(b * (j : ℝ)) = -b * (j : ℝ) by ring] at hden
        have hnum : 1 + Real.exp (-b * j) ≤ 2 := by
          have : Real.exp (-b * j) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          linarith
        have hcub : (1 / 8 : ℝ) ≤ (1 - Real.exp (-b * j)) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hden 3
          linarith [show ((1 / 2 : ℝ) ^ 3) = 1 / 8 by norm_num]
        have hfrac : (1 + Real.exp (-b * j)) / (1 - Real.exp (-b * j)) ^ 3 ≤ 16 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        calc (j : ℝ) ^ 2 * (Real.exp (-b * j) * (1 + Real.exp (-b * j)) / (1 - Real.exp (-b * j)) ^ 3)
            = (j : ℝ) ^ 2 * Real.exp (-b * j) * ((1 + Real.exp (-b * j)) / (1 - Real.exp (-b * j)) ^ 3) := by ring
          _ ≤ (j : ℝ) ^ 2 * Real.exp (-b * j) * 16 := mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = 16 * (j : ℝ) ^ 2 * Real.exp (-b * j) := by ring
    _ = 16 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2 * (Real.exp (-b)) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ 16 * (Real.exp (-b) * (1 + Real.exp (-b)) / (1 - Real.exp (-b)) ^ 3) :=
        mul_le_mul_of_nonneg_left
          (sum_nat_sq_mul_pow_le (Real.exp (-b)) (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb0)) N) (by norm_num)
    _ ≤ 256 * Real.exp (-b) := by
        have hden := one_half_le_one_sub_exp_neg b hb1
        have hnum : 1 + Real.exp (-b) ≤ 2 := by
          have : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith
        have hcub : (1 / 8 : ℝ) ≤ (1 - Real.exp (-b)) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hden 3
          linarith [show ((1 / 2 : ℝ) ^ 3) = 1 / 8 by norm_num]
        have hfrac : (1 + Real.exp (-b)) / (1 - Real.exp (-b)) ^ 3 ≤ 16 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have : Real.exp (-b) * (1 + Real.exp (-b)) / (1 - Real.exp (-b)) ^ 3 =
            Real.exp (-b) * ((1 + Real.exp (-b)) / (1 - Real.exp (-b)) ^ 3) := by ring
        rw [this]
        nlinarith [Real.exp_pos (-b)]

lemma T3_summable_and_upper (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Summable (fun m : ℕ => (m : ℝ) ^ 2 * (tau3 m : ℝ) * Real.exp (-a * (m : ℝ))) ∧
      T3 a ≤ (1 / a ^ 3) * ((Real.log (1 / a)) ^ 2 + 53 * Real.log (1 / a) + 821) := by
  refine summable_and_tsum_le_of_Icc_le (by simp) (fun m => by positivity) fun N => ?_
  have hf : ∀ m : ℕ, 0 ≤ (m : ℝ) ^ 2 * Real.exp (-a * (m : ℝ)) := fun m => by positivity
  have hrew : ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ 2 * (tau3 m : ℝ) * Real.exp (-a * (m : ℝ)) =
      ∑ m ∈ Finset.Icc 1 N, (tau3 m : ℝ) * ((m : ℝ) ^ 2 * Real.exp (-a * (m : ℝ))) :=
    Finset.sum_congr rfl fun m _ => by ring
  rw [hrew]
  refine le_trans (sum_tau3_mul_le_triple (fun m => (m : ℝ) ^ 2 * Real.exp (-a * (m : ℝ))) hf N) ?_
  have hinner : ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        ((i * j * k : ℕ) : ℝ) ^ 2 * Real.exp (-a * ((i * j * k : ℕ) : ℝ)) ≤
      ∑ i ∈ Finset.Icc 1 N, (i : ℝ) ^ 2 *
        (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2 *
          (Real.exp (-a * i * j) * (1 + Real.exp (-a * i * j)) / (1 - Real.exp (-a * i * j)) ^ 3)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have haij : 0 < a * (i : ℝ) * (j : ℝ) := by positivity
    have heq : ∑ k ∈ Finset.Icc 1 N, ((i * j * k : ℕ) : ℝ) ^ 2 * Real.exp (-a * ((i * j * k : ℕ) : ℝ)) =
        (i : ℝ) ^ 2 * ((j : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 2 * (Real.exp (-a * (i : ℝ) * (j : ℝ))) ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    rw [heq]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    exact sum_nat_sq_mul_pow_le (Real.exp (-a * i * j)) (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith)) N
  refine le_trans hinner ?_
  set M := Nat.floor (1 / a)
  have hM1 : 1 ≤ M := Nat.le_floor (by rw [Nat.cast_one, one_le_div ha0]; exact ha1)
  have hM_le : (M : ℝ) ≤ 1 / a := Nat.floor_le (by positivity)
  have hM_lt : 1 / a < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / a)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun i => i ≤ M)]
  have hpart1 : ∑ i ∈ (Finset.Icc 1 N).filter (fun i => i ≤ M), (i : ℝ) ^ 2 *
        (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2 *
          (Real.exp (-a * i * j) * (1 + Real.exp (-a * i * j)) / (1 - Real.exp (-a * i * j)) ^ 3)) ≤
      (1 / a ^ 3) * ((Real.log (1 / a)) ^ 2 + 53 * Real.log (1 / a) + 53) := by
    calc ∑ i ∈ (Finset.Icc 1 N).filter (fun i => i ≤ M), (i : ℝ) ^ 2 *
            (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2 *
              (Real.exp (-a * i * j) * (1 + Real.exp (-a * i * j)) / (1 - Real.exp (-a * i * j)) ^ 3))
        ≤ ∑ i ∈ (Finset.Icc 1 N).filter (fun i => i ≤ M),
            (1 / (a ^ 3 * (i : ℝ))) * (2 * Real.log (1 / a) - 2 * Real.log (i : ℝ) + 51) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
          have hiM : i ≤ M := (Finset.mem_filter.mp hi).2
          have hai0 : 0 < a * (i : ℝ) := by positivity
          have hai1 : a * (i : ℝ) ≤ 1 := by
            have : (i : ℝ) ≤ 1 / a := le_trans (by exact_mod_cast hiM) hM_le
            rwa [le_div_iff₀ ha0, mul_comm] at this
          have hT2 := T2_upper_small (a * (i : ℝ)) hai0 hai1 N
          have hlog : Real.log (1 / (a * (i : ℝ))) = Real.log (1 / a) - Real.log (i : ℝ) := by
            rw [show 1 / (a * (i : ℝ)) = (1 / a) / (i : ℝ) by ring,
              Real.log_div (by positivity) (by positivity)]
          have hrew2 : ∀ j : ℕ, -a * (i : ℝ) * (j : ℝ) = -(a * (i : ℝ)) * (j : ℝ) := fun _ => by ring
          simp_rw [hrew2]
          calc (i : ℝ) ^ 2 * (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2 *
                  (Real.exp (-(a * (i : ℝ)) * j) * (1 + Real.exp (-(a * (i : ℝ)) * j)) /
                    (1 - Real.exp (-(a * (i : ℝ)) * j)) ^ 3))
              ≤ (i : ℝ) ^ 2 * ((1 / (a * (i : ℝ)) ^ 3) * (2 * Real.log (1 / (a * (i : ℝ))) + 51)) :=
                mul_le_mul_of_nonneg_left hT2 (by positivity)
            _ = (1 / (a ^ 3 * (i : ℝ))) * (2 * Real.log (1 / a) - 2 * Real.log (i : ℝ) + 51) := by
                rw [hlog]
                have hipos : (0 : ℝ) < i := by positivity
                field_simp [ha0.ne', hipos.ne']
      _ ≤ ∑ i ∈ Finset.Icc 1 M,
            (1 / (a ^ 3 * (i : ℝ))) * (2 * Real.log (1 / a) - 2 * Real.log (i : ℝ) + 51) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ => ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; exact ⟨hi.1.1, hi.2⟩
          · have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
            have hiM : i ≤ M := (Finset.mem_Icc.mp hi).2
            have hlog : Real.log (i : ℝ) ≤ Real.log (1 / a) :=
              Real.log_le_log (by positivity) (le_trans (by exact_mod_cast hiM) hM_le)
            exact mul_nonneg (by positivity) (by linarith)
      _ = (1 / a ^ 3) * ((2 * Real.log (1 / a) + 51) * Hsum M - 2 * Lsum M) := by
          simp only [Hsum, Lsum, mul_sub, Finset.mul_sum]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (1 / a ^ 3) * ((Real.log (1 / a)) ^ 2 + 53 * Real.log (1 / a) + 53) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hH := Hsum_le_log_add_one M hM1
          have hL := Lsum_ge M hM1
          have hlog_lo : Real.log (M : ℝ) ≤ Real.log (1 / a) := Real.log_le_log (by positivity) hM_le
          have hlog_hi : Real.log (1 / a) ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_one]
            exact Real.log_le_log (by positivity) hM_lt.le
          have hlog0 : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [one_le_div ha0]; exact ha1)
          nlinarith
  have hpart2 : ∑ i ∈ (Finset.Icc 1 N).filter (fun i => ¬ i ≤ M), (i : ℝ) ^ 2 *
        (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2 *
          (Real.exp (-a * i * j) * (1 + Real.exp (-a * i * j)) / (1 - Real.exp (-a * i * j)) ^ 3)) ≤
      768 / a ^ 3 := by
    calc ∑ i ∈ (Finset.Icc 1 N).filter (fun i => ¬ i ≤ M), (i : ℝ) ^ 2 *
            (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2 *
              (Real.exp (-a * i * j) * (1 + Real.exp (-a * i * j)) / (1 - Real.exp (-a * i * j)) ^ 3))
        ≤ ∑ i ∈ (Finset.Icc 1 N).filter (fun i => ¬ i ≤ M), 256 * (i : ℝ) ^ 2 * Real.exp (-a * (i : ℝ)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have higt : M + 1 ≤ i := by have := (Finset.mem_filter.mp hi).2; omega
          have hai1 : 1 ≤ a * (i : ℝ) := by
            have hir : (M : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast higt
            have : 1 / a ≤ (i : ℝ) := le_trans hM_lt.le hir
            rwa [div_le_iff₀ ha0, mul_comm] at this
          have hT2 := T2_upper_large (a * (i : ℝ)) hai1 N
          have hrew2 : ∀ j : ℕ, -a * (i : ℝ) * (j : ℝ) = -(a * (i : ℝ)) * (j : ℝ) := fun _ => by ring
          simp_rw [hrew2]
          have hmul := mul_le_mul_of_nonneg_left hT2 (by positivity : (0 : ℝ) ≤ (i : ℝ) ^ 2)
          linarith [show (i : ℝ) ^ 2 * (256 * Real.exp (-(a * (i : ℝ)))) =
            256 * (i : ℝ) ^ 2 * Real.exp (-a * (i : ℝ)) by ring_nf]
      _ ≤ ∑ i ∈ Finset.Icc 1 N, 256 * (i : ℝ) ^ 2 * Real.exp (-a * (i : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = 256 * ∑ i ∈ Finset.Icc 1 N, (i : ℝ) ^ 2 * (Real.exp (-a)) ^ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ 256 * (Real.exp (-a) * (1 + Real.exp (-a)) / (1 - Real.exp (-a)) ^ 3) :=
          mul_le_mul_of_nonneg_left
            (sum_nat_sq_mul_pow_le (Real.exp (-a)) (Real.exp_pos _).le
              (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha0)) N) (by norm_num)
      _ ≤ 256 * ((2 + a) / a ^ 3) := mul_le_mul_of_nonneg_left (g2_upper a ha0 ha1) (by norm_num)
      _ ≤ 768 / a ^ 3 := by
          have : (2 + a) / a ^ 3 ≤ 3 / a ^ 3 := div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith [show 256 * (3 / a ^ 3) = 768 / a ^ 3 by ring]
  linarith [show (1 / a ^ 3) * ((Real.log (1 / a)) ^ 2 + 53 * Real.log (1 / a) + 53) + 768 / a ^ 3 =
    (1 / a ^ 3) * ((Real.log (1 / a)) ^ 2 + 53 * Real.log (1 / a) + 821) by ring]

lemma T3_summable (a : ℝ) (ha0 : 0 < a) :
    Summable (fun m : ℕ => (m : ℝ) ^ 2 * (tau3 m : ℝ) * Real.exp (-a * (m : ℝ))) := by
  by_cases ha1 : a ≤ 1
  · exact (T3_summable_and_upper a ha0 ha1).1
  · refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      (T3_summable_and_upper 1 zero_lt_one le_rfl).1
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith

lemma T3_lower (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (1 / a ^ 3) * ((Real.log (1 / a)) ^ 2 - 3 * Real.log (1 / a) - 4) ≤ T3 a := by
  set M := Nat.floor (1 / a)
  have hM1 : 1 ≤ M := Nat.le_floor (by rw [Nat.cast_one, one_le_div ha0]; exact ha1)
  have hM_le : (M : ℝ) ≤ 1 / a := Nat.floor_le (by positivity)
  have hM_lt : 1 / a < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / a)
  have hsum := T3_summable a ha0
  have hsub_le : ∀ N, M ≤ N →
      ∑ i ∈ Finset.Icc 1 M, (i : ℝ) ^ 2 *
        (∑ j ∈ Finset.Icc 1 (Nat.floor (1 / (a * i))), (j : ℝ) ^ 2 *
          (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 2 * (Real.exp (-a * i * j)) ^ k)) ≤ T3 a := by
    intro N hMN
    have h1 : ∑ i ∈ Finset.Icc 1 M, (i : ℝ) ^ 2 *
        (∑ j ∈ Finset.Icc 1 (Nat.floor (1 / (a * i))), (j : ℝ) ^ 2 *
          (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 2 * (Real.exp (-a * i * j)) ^ k)) ≤
        ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
          ((i * j * k : ℕ) : ℝ) ^ 2 * Real.exp (-a * ((i * j * k : ℕ) : ℝ)) := by
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMN)
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
      refine Finset.sum_le_sum fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hfl : Nat.floor (1 / (a * (i : ℝ))) ≤ N := by
        have hle1 : 1 / (a * (i : ℝ)) ≤ 1 / a :=
          div_le_div_of_nonneg_left zero_le_one ha0 (by nlinarith [show (1 : ℝ) ≤ i by exact_mod_cast hi1])
        exact le_trans (Nat.floor_mono hle1) hMN
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hfl)
        (fun _ _ _ => mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => by positivity)))) ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have h2 := triple_le_sum_tau3_mul (fun m => (m : ℝ) ^ 2 * Real.exp (-a * (m : ℝ)))
      (fun _ => by positivity) N
    have h3 : ∑ m ∈ Finset.Icc 1 (N ^ 3), (tau3 m : ℝ) * ((m : ℝ) ^ 2 * Real.exp (-a * (m : ℝ))) =
        ∑ m ∈ Finset.Icc 1 (N ^ 3), (m : ℝ) ^ 2 * (tau3 m : ℝ) * Real.exp (-a * (m : ℝ)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    have h4 : ∑ m ∈ Finset.Icc 1 (N ^ 3), (m : ℝ) ^ 2 * (tau3 m : ℝ) * Real.exp (-a * (m : ℝ)) ≤ T3 a :=
      hsum.sum_le_tsum (Finset.Icc 1 (N ^ 3)) (fun _ _ => by positivity)
    linarith
  have htend : Tendsto (fun N : ℕ => ∑ i ∈ Finset.Icc 1 M, (i : ℝ) ^ 2 *
        (∑ j ∈ Finset.Icc 1 (Nat.floor (1 / (a * i))), (j : ℝ) ^ 2 *
          (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 2 * (Real.exp (-a * i * j)) ^ k)))
      atTop
      (nhds (∑ i ∈ Finset.Icc 1 M, (i : ℝ) ^ 2 *
        (∑ j ∈ Finset.Icc 1 (Nat.floor (1 / (a * i))), (j : ℝ) ^ 2 *
          (Real.exp (-a * i * j) * (1 + Real.exp (-a * i * j)) / (1 - Real.exp (-a * i * j)) ^ 3)))) := by
    refine tendsto_finsetSum _ fun i hi => Tendsto.const_mul _ ?_
    refine tendsto_finsetSum _ fun j hj => Tendsto.const_mul _ ?_
    have hi1 : (0 : ℝ) < (i : ℝ) := by have := (Finset.mem_Icc.mp hi).1; positivity
    have hj1 : (0 : ℝ) < (j : ℝ) := by have := (Finset.mem_Icc.mp hj).1; positivity
    have hpos : 0 < a * (i : ℝ) * (j : ℝ) := by positivity
    exact tendsto_sum_nat_sq_mul_pow (Real.exp (-a * i * j)) (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))
  have hlim_le : ∑ i ∈ Finset.Icc 1 M, (i : ℝ) ^ 2 *
        (∑ j ∈ Finset.Icc 1 (Nat.floor (1 / (a * i))), (j : ℝ) ^ 2 *
          (Real.exp (-a * i * j) * (1 + Real.exp (-a * i * j)) / (1 - Real.exp (-a * i * j)) ^ 3)) ≤ T3 a :=
    le_of_tendsto htend (eventually_atTop.mpr ⟨M, hsub_le⟩)
  refine le_trans ?_ hlim_le
  have hinner_lo : ∀ i ∈ Finset.Icc 1 M,
      (1 / (a ^ 3 * (i : ℝ))) * (2 * Real.log (1 / a) - 2 * Real.log (i : ℝ) - 3) ≤
      (i : ℝ) ^ 2 * (∑ j ∈ Finset.Icc 1 (Nat.floor (1 / (a * i))), (j : ℝ) ^ 2 *
        (Real.exp (-a * i * j) * (1 + Real.exp (-a * i * j)) / (1 - Real.exp (-a * i * j)) ^ 3)) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hiM : i ≤ M := (Finset.mem_Icc.mp hi).2
    set b := a * (i : ℝ)
    have hb0 : 0 < b := by positivity
    have hb1 : b ≤ 1 := by
      have : (i : ℝ) ≤ 1 / a := le_trans (by exact_mod_cast hiM) hM_le
      rwa [le_div_iff₀ ha0, mul_comm] at this
    set Mj := Nat.floor (1 / b)
    have hMj_le : (Mj : ℝ) ≤ 1 / b := Nat.floor_le (by positivity)
    have hMj_lt : 1 / b < (Mj : ℝ) + 1 := Nat.lt_floor_add_one (1 / b)
    have h1 : (1 / b ^ 3) * (2 * Real.log (1 / b) - 3) ≤
        ∑ j ∈ Finset.Icc 1 Mj, (j : ℝ) ^ 2 *
          (Real.exp (-b * j) * (1 + Real.exp (-b * j)) / (1 - Real.exp (-b * j)) ^ 3) := by
      have hterm : ∑ j ∈ Finset.Icc 1 Mj, (2 / (b ^ 3 * (j : ℝ)) - 3 / b ^ 2) ≤
          ∑ j ∈ Finset.Icc 1 Mj, (j : ℝ) ^ 2 *
            (Real.exp (-b * j) * (1 + Real.exp (-b * j)) / (1 - Real.exp (-b * j)) ^ 3) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hbj : 0 < b * (j : ℝ) := by positivity
        have hge := g2_lower (b * (j : ℝ)) hbj
        rw [show -(b * (j : ℝ)) = -b * (j : ℝ) by ring] at hge
        have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ (j : ℝ) ^ 2)
        have hrew : (j : ℝ) ^ 2 * ((2 - 3 * (b * (j : ℝ))) / (b * (j : ℝ)) ^ 3) =
            2 / (b ^ 3 * (j : ℝ)) - 3 / b ^ 2 := by
          have hjpos : (0 : ℝ) < j := by positivity
          field_simp [hb0.ne', hjpos.ne']
        linarith
      refine le_trans ?_ hterm
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hH : ∑ j ∈ Finset.Icc 1 Mj, 2 / (b ^ 3 * (j : ℝ)) = (2 / b ^ 3) * Hsum Mj := by
        simp only [Hsum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hH]
      have hlogH : Real.log (1 / b) ≤ Hsum Mj := by
        have := log_add_one_le_Hsum Mj
        rw [Nat.cast_add, Nat.cast_one] at this
        exact le_trans (Real.log_le_log (by positivity) hMj_lt.le) this
      have hcard : ((Mj + 1 - 1 : ℕ) : ℝ) = (Mj : ℝ) := by simp
      rw [hcard]
      have hMj_bd : (Mj : ℝ) * (3 / b ^ 2) ≤ 3 / b ^ 3 := by
        have := mul_le_mul_of_nonneg_right hMj_le (by positivity : (0 : ℝ) ≤ 3 / b ^ 2)
        linarith [show (1 / b) * (3 / b ^ 2) = 3 / b ^ 3 by ring]
      have : (2 / b ^ 3) * Real.log (1 / b) ≤ (2 / b ^ 3) * Hsum Mj :=
        mul_le_mul_of_nonneg_left hlogH (by positivity)
      linarith [show (1 / b ^ 3) * (2 * Real.log (1 / b) - 3) =
        (2 / b ^ 3) * Real.log (1 / b) - 3 / b ^ 3 by ring]
    have hlog : Real.log (1 / b) = Real.log (1 / a) - Real.log (i : ℝ) := by
      rw [show 1 / b = (1 / a) / (i : ℝ) by dsimp [b]; ring,
        Real.log_div (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (i : ℝ) ^ 2)
    have hrew_l : (i : ℝ) ^ 2 * ((1 / b ^ 3) * (2 * Real.log (1 / b) - 3)) =
        (1 / (a ^ 3 * (i : ℝ))) * (2 * Real.log (1 / a) - 2 * Real.log (i : ℝ) - 3) := by
      rw [hlog]; dsimp [b]
      have hipos : (0 : ℝ) < i := by positivity
      field_simp [ha0.ne', hipos.ne']
    have hrew_r : ∀ j : ℕ, -b * (j : ℝ) = -a * (i : ℝ) * (j : ℝ) := fun _ => by dsimp [b]; ring
    simp_rw [hrew_r] at hmul
    linarith
  calc (1 / a ^ 3) * ((Real.log (1 / a)) ^ 2 - 3 * Real.log (1 / a) - 4)
      ≤ (1 / a ^ 3) * ((2 * Real.log (1 / a) - 3) * Hsum M - 2 * Lsum M) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hH_lo : Real.log (1 / a) ≤ Hsum M := by
          have := log_add_one_le_Hsum M
          rw [Nat.cast_add, Nat.cast_one] at this
          exact le_trans (Real.log_le_log (by positivity) hM_lt.le) this
        have hH_hi : Hsum M ≤ Real.log (1 / a) + 1 := by
          have := Hsum_le_log_add_one M hM1
          have := Real.log_le_log (by positivity) hM_le
          linarith
        have hL_hi : Lsum M ≤ (1 / 2 : ℝ) * (Real.log (1 / a)) ^ 2 + 1 / 2 := by
          have hL := Lsum_le M hM1
          have hlog_lo : Real.log (M : ℝ) ≤ Real.log (1 / a) :=
            Real.log_le_log (by positivity) hM_le
          have hlogM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
          nlinarith
        have hlog0 : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [one_le_div ha0]; exact ha1)
        nlinarith
    _ = ∑ i ∈ Finset.Icc 1 M, (1 / (a ^ 3 * (i : ℝ))) * (2 * Real.log (1 / a) - 2 * Real.log (i : ℝ) - 3) := by
        simp only [Hsum, Lsum, mul_sub, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ Finset.Icc 1 M, (i : ℝ) ^ 2 *
          (∑ j ∈ Finset.Icc 1 (Nat.floor (1 / (a * i))), (j : ℝ) ^ 2 *
            (Real.exp (-a * i * j) * (1 + Real.exp (-a * i * j)) / (1 - Real.exp (-a * i * j)) ^ 3)) :=
        Finset.sum_le_sum hinner_lo

lemma U2_upper_small (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 3 * (6 * Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 4) ≤
      (1746 / b ^ 4) * (Real.log (1 / b) + 1) := by
  set M := Nat.floor (1 / b)
  have hM1 : 1 ≤ M := Nat.le_floor (by rw [Nat.cast_one, one_le_div hb0]; exact hb1)
  have hM_le : (M : ℝ) ≤ 1 / b := Nat.floor_le (by positivity)
  have hlog0 : 0 ≤ Real.log (1 / b) := Real.log_nonneg (by rw [one_le_div hb0]; exact hb1)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun j => j ≤ M)]
  have h1 : ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j ≤ M),
        (j : ℝ) ^ 3 * (6 * Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 4) ≤
      (18 / b ^ 4) * (Real.log (1 / b) + 1) := by
    calc ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j ≤ M),
            (j : ℝ) ^ 3 * (6 * Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 4)
        ≤ ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j ≤ M), 18 / (b ^ 4 * (j : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
          have hjM : j ≤ M := (Finset.mem_filter.mp hj).2
          have hbj0 : 0 < b * (j : ℝ) := by positivity
          have hbj1 : b * (j : ℝ) ≤ 1 := by
            have : (j : ℝ) ≤ 1 / b := le_trans (by exact_mod_cast hjM) hM_le
            rwa [le_div_iff₀ hb0, mul_comm] at this
          have hg := g3_upper (b * (j : ℝ)) hbj0 hbj1
          rw [show -(b * (j : ℝ)) = -b * (j : ℝ) by ring] at hg
          calc (j : ℝ) ^ 3 * (6 * Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 4)
              ≤ (j : ℝ) ^ 3 * (18 / (b * (j : ℝ)) ^ 4) := mul_le_mul_of_nonneg_left hg (by positivity)
            _ = 18 / (b ^ 4 * (j : ℝ)) := by
                have hjpos : (0 : ℝ) < j := by positivity
                field_simp [hb0.ne', hjpos.ne']
      _ ≤ ∑ j ∈ Finset.Icc 1 M, 18 / (b ^ 4 * (j : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; exact ⟨hj.1.1, hj.2⟩
      _ = (18 / b ^ 4) * Hsum M := by
          simp only [Hsum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (18 / b ^ 4) * (Real.log (1 / b) + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := Hsum_le_log_add_one M hM1
          have := Real.log_le_log (by positivity) hM_le
          linarith
  have h2 : ∑ j ∈ (Finset.Icc 1 N).filter (fun j => ¬ j ≤ M),
        (j : ℝ) ^ 3 * (6 * Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 4) ≤
      1728 / b ^ 4 := by
    calc ∑ j ∈ (Finset.Icc 1 N).filter (fun j => ¬ j ≤ M),
            (j : ℝ) ^ 3 * (6 * Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 4)
        ≤ ∑ j ∈ (Finset.Icc 1 N).filter (fun j => ¬ j ≤ M), 96 * (j : ℝ) ^ 3 * Real.exp (-b * j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjgt : M + 1 ≤ j := by have := (Finset.mem_filter.mp hj).2; omega
          have hbj1 : 1 ≤ b * (j : ℝ) := by
            have hlt : 1 / b < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / b)
            have hjr : (M : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjgt
            have : 1 / b ≤ (j : ℝ) := le_trans hlt.le hjr
            rwa [div_le_iff₀ hb0, mul_comm] at this
          have hden := one_half_le_one_sub_exp_neg (b * (j : ℝ)) hbj1
          rw [show -(b * (j : ℝ)) = -b * (j : ℝ) by ring] at hden
          have h4 : (1 / 16 : ℝ) ≤ (1 - Real.exp (-b * j)) ^ 4 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hden 4
            linarith [show ((1 / 2 : ℝ) ^ 4) = 1 / 16 by norm_num]
          have hinv : 6 / (1 - Real.exp (-b * j)) ^ 4 ≤ 96 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          calc (j : ℝ) ^ 3 * (6 * Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 4)
              = (j : ℝ) ^ 3 * Real.exp (-b * j) * (6 / (1 - Real.exp (-b * j)) ^ 4) := by ring
            _ ≤ (j : ℝ) ^ 3 * Real.exp (-b * j) * 96 := mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = 96 * (j : ℝ) ^ 3 * Real.exp (-b * j) := by ring
      _ ≤ ∑ j ∈ Finset.Icc 1 N, 96 * (j : ℝ) ^ 3 * Real.exp (-b * j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = 96 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 3 * (Real.exp (-b)) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ 96 * (6 * Real.exp (-b) / (1 - Real.exp (-b)) ^ 4) :=
          mul_le_mul_of_nonneg_left
            (sum_nat_cube_mul_pow_le (Real.exp (-b)) (Real.exp_pos _).le
              (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb0)) N) (by norm_num)
      _ ≤ 96 * (18 / b ^ 4) := mul_le_mul_of_nonneg_left (g3_upper b hb0 hb1) (by norm_num)
      _ = 1728 / b ^ 4 := by ring
  have h3 : 1728 / b ^ 4 ≤ (1728 / b ^ 4) * (Real.log (1 / b) + 1) := by
    have : (1 : ℝ) ≤ Real.log (1 / b) + 1 := by linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1728 / b ^ 4)
    linarith
  linarith [show (18 / b ^ 4) * (Real.log (1 / b) + 1) + (1728 / b ^ 4) * (Real.log (1 / b) + 1) =
    (1746 / b ^ 4) * (Real.log (1 / b) + 1) by ring]

lemma U2_upper_large (b : ℝ) (hb1 : 1 ≤ b) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 3 * (6 * Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 4) ≤
      9216 * Real.exp (-b) := by
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  calc ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 3 * (6 * Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 4)
      ≤ ∑ j ∈ Finset.Icc 1 N, 96 * (j : ℝ) ^ 3 * Real.exp (-b * j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have hbj1 : 1 ≤ b * (j : ℝ) := by nlinarith
        have hden := one_half_le_one_sub_exp_neg (b * (j : ℝ)) hbj1
        rw [show -(b * (j : ℝ)) = -b * (j : ℝ) by ring] at hden
        have h4 : (1 / 16 : ℝ) ≤ (1 - Real.exp (-b * j)) ^ 4 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hden 4
          linarith [show ((1 / 2 : ℝ) ^ 4) = 1 / 16 by norm_num]
        have hinv : 6 / (1 - Real.exp (-b * j)) ^ 4 ≤ 96 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        calc (j : ℝ) ^ 3 * (6 * Real.exp (-b * j) / (1 - Real.exp (-b * j)) ^ 4)
            = (j : ℝ) ^ 3 * Real.exp (-b * j) * (6 / (1 - Real.exp (-b * j)) ^ 4) := by ring
          _ ≤ (j : ℝ) ^ 3 * Real.exp (-b * j) * 96 := mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = 96 * (j : ℝ) ^ 3 * Real.exp (-b * j) := by ring
    _ = 96 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 3 * (Real.exp (-b)) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ 96 * (6 * Real.exp (-b) / (1 - Real.exp (-b)) ^ 4) :=
        mul_le_mul_of_nonneg_left
          (sum_nat_cube_mul_pow_le (Real.exp (-b)) (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb0)) N) (by norm_num)
    _ ≤ 9216 * Real.exp (-b) := by
        have hden := one_half_le_one_sub_exp_neg b hb1
        have h4 : (1 / 16 : ℝ) ≤ (1 - Real.exp (-b)) ^ 4 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hden 4
          linarith [show ((1 / 2 : ℝ) ^ 4) = 1 / 16 by norm_num]
        have hinv : 6 / (1 - Real.exp (-b)) ^ 4 ≤ 96 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have : 6 * Real.exp (-b) / (1 - Real.exp (-b)) ^ 4 =
            Real.exp (-b) * (6 / (1 - Real.exp (-b)) ^ 4) := by ring
        rw [this]
        nlinarith [Real.exp_pos (-b)]

lemma U3_summable_and_upper (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Summable (fun m : ℕ => (m : ℝ) ^ 3 * (tau3 m : ℝ) * Real.exp (-a * (m : ℝ))) ∧
      U3 a ≤ (200000 / a ^ 4) * (Real.log (1 / a) + 1) ^ 2 := by
  refine summable_and_tsum_le_of_Icc_le (by simp) (fun m => by positivity) fun N => ?_
  have hf : ∀ m : ℕ, 0 ≤ (m : ℝ) ^ 3 * Real.exp (-a * (m : ℝ)) := fun m => by positivity
  have hrew : ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ 3 * (tau3 m : ℝ) * Real.exp (-a * (m : ℝ)) =
      ∑ m ∈ Finset.Icc 1 N, (tau3 m : ℝ) * ((m : ℝ) ^ 3 * Real.exp (-a * (m : ℝ))) :=
    Finset.sum_congr rfl fun m _ => by ring
  rw [hrew]
  refine le_trans (sum_tau3_mul_le_triple (fun m => (m : ℝ) ^ 3 * Real.exp (-a * (m : ℝ))) hf N) ?_
  have hinner : ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        ((i * j * k : ℕ) : ℝ) ^ 3 * Real.exp (-a * ((i * j * k : ℕ) : ℝ)) ≤
      ∑ i ∈ Finset.Icc 1 N, (i : ℝ) ^ 3 *
        (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 3 *
          (6 * Real.exp (-a * i * j) / (1 - Real.exp (-a * i * j)) ^ 4)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have haij : 0 < a * (i : ℝ) * (j : ℝ) := by positivity
    have heq : ∑ k ∈ Finset.Icc 1 N, ((i * j * k : ℕ) : ℝ) ^ 3 * Real.exp (-a * ((i * j * k : ℕ) : ℝ)) =
        (i : ℝ) ^ 3 * ((j : ℝ) ^ 3 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ 3 * (Real.exp (-a * (i : ℝ) * (j : ℝ))) ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [heq]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    exact sum_nat_cube_mul_pow_le (Real.exp (-a * i * j)) (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith)) N
  refine le_trans hinner ?_
  set M := Nat.floor (1 / a)
  have hM1 : 1 ≤ M := Nat.le_floor (by rw [Nat.cast_one, one_le_div ha0]; exact ha1)
  have hM_le : (M : ℝ) ≤ 1 / a := Nat.floor_le (by positivity)
  have hM_lt : 1 / a < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / a)
  have hlog0 : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [one_le_div ha0]; exact ha1)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun i => i ≤ M)]
  have hpart1 : ∑ i ∈ (Finset.Icc 1 N).filter (fun i => i ≤ M), (i : ℝ) ^ 3 *
        (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 3 *
          (6 * Real.exp (-a * i * j) / (1 - Real.exp (-a * i * j)) ^ 4)) ≤
      (1746 / a ^ 4) * (Real.log (1 / a) + 1) ^ 2 := by
    calc ∑ i ∈ (Finset.Icc 1 N).filter (fun i => i ≤ M), (i : ℝ) ^ 3 *
            (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 3 *
              (6 * Real.exp (-a * i * j) / (1 - Real.exp (-a * i * j)) ^ 4))
        ≤ ∑ i ∈ (Finset.Icc 1 N).filter (fun i => i ≤ M),
            (1746 / (a ^ 4 * (i : ℝ))) * (Real.log (1 / a) + 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
          have hiM : i ≤ M := (Finset.mem_filter.mp hi).2
          have hai0 : 0 < a * (i : ℝ) := by positivity
          have hai1 : a * (i : ℝ) ≤ 1 := by
            have : (i : ℝ) ≤ 1 / a := le_trans (by exact_mod_cast hiM) hM_le
            rwa [le_div_iff₀ ha0, mul_comm] at this
          have hU2 := U2_upper_small (a * (i : ℝ)) hai0 hai1 N
          have hlog : Real.log (1 / (a * (i : ℝ))) ≤ Real.log (1 / a) := by
            refine Real.log_le_log (by positivity) ?_
            have hi1r : (1 : ℝ) ≤ i := by exact_mod_cast hi1
            exact div_le_div_of_nonneg_left zero_le_one ha0 (by nlinarith)
          have hrew2 : ∀ j : ℕ, -a * (i : ℝ) * (j : ℝ) = -(a * (i : ℝ)) * (j : ℝ) := fun _ => by ring
          simp_rw [hrew2]
          calc (i : ℝ) ^ 3 * (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 3 *
                  (6 * Real.exp (-(a * (i : ℝ)) * j) / (1 - Real.exp (-(a * (i : ℝ)) * j)) ^ 4))
              ≤ (i : ℝ) ^ 3 * ((1746 / (a * (i : ℝ)) ^ 4) * (Real.log (1 / (a * (i : ℝ))) + 1)) :=
                mul_le_mul_of_nonneg_left hU2 (by positivity)
            _ ≤ (i : ℝ) ^ 3 * ((1746 / (a * (i : ℝ)) ^ 4) * (Real.log (1 / a) + 1)) := by
                gcongr
            _ = (1746 / (a ^ 4 * (i : ℝ))) * (Real.log (1 / a) + 1) := by
                have hipos : (0 : ℝ) < i := by positivity
                field_simp [ha0.ne', hipos.ne']
      _ ≤ ∑ i ∈ Finset.Icc 1 M, (1746 / (a ^ 4 * (i : ℝ))) * (Real.log (1 / a) + 1) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; exact ⟨hi.1.1, hi.2⟩
      _ = (1746 / a ^ 4) * (Real.log (1 / a) + 1) * Hsum M := by
          simp only [Hsum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (1746 / a ^ 4) * (Real.log (1 / a) + 1) ^ 2 := by
          have hH := Hsum_le_log_add_one M hM1
          have hlog : Real.log (M : ℝ) ≤ Real.log (1 / a) := Real.log_le_log (by positivity) hM_le
          have hHM : Hsum M ≤ Real.log (1 / a) + 1 := by linarith
          have := mul_le_mul_of_nonneg_left hHM (by positivity : (0 : ℝ) ≤ (1746 / a ^ 4) * (Real.log (1 / a) + 1))
          linarith [show (1746 / a ^ 4) * (Real.log (1 / a) + 1) * (Real.log (1 / a) + 1) =
            (1746 / a ^ 4) * (Real.log (1 / a) + 1) ^ 2 by ring]
  have hpart2 : ∑ i ∈ (Finset.Icc 1 N).filter (fun i => ¬ i ≤ M), (i : ℝ) ^ 3 *
        (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 3 *
          (6 * Real.exp (-a * i * j) / (1 - Real.exp (-a * i * j)) ^ 4)) ≤
      165888 / a ^ 4 := by
    calc ∑ i ∈ (Finset.Icc 1 N).filter (fun i => ¬ i ≤ M), (i : ℝ) ^ 3 *
            (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 3 *
              (6 * Real.exp (-a * i * j) / (1 - Real.exp (-a * i * j)) ^ 4))
        ≤ ∑ i ∈ (Finset.Icc 1 N).filter (fun i => ¬ i ≤ M), 9216 * (i : ℝ) ^ 3 * Real.exp (-a * (i : ℝ)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have higt : M + 1 ≤ i := by have := (Finset.mem_filter.mp hi).2; omega
          have hai1 : 1 ≤ a * (i : ℝ) := by
            have hir : (M : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast higt
            have : 1 / a ≤ (i : ℝ) := le_trans hM_lt.le hir
            rwa [div_le_iff₀ ha0, mul_comm] at this
          have hU2 := U2_upper_large (a * (i : ℝ)) hai1 N
          have hrew2 : ∀ j : ℕ, -a * (i : ℝ) * (j : ℝ) = -(a * (i : ℝ)) * (j : ℝ) := fun _ => by ring
          simp_rw [hrew2]
          have hmul := mul_le_mul_of_nonneg_left hU2 (by positivity : (0 : ℝ) ≤ (i : ℝ) ^ 3)
          linarith [show (i : ℝ) ^ 3 * (9216 * Real.exp (-(a * (i : ℝ)))) =
            9216 * (i : ℝ) ^ 3 * Real.exp (-a * (i : ℝ)) by ring_nf]
      _ ≤ ∑ i ∈ Finset.Icc 1 N, 9216 * (i : ℝ) ^ 3 * Real.exp (-a * (i : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = 9216 * ∑ i ∈ Finset.Icc 1 N, (i : ℝ) ^ 3 * (Real.exp (-a)) ^ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ 9216 * (6 * Real.exp (-a) / (1 - Real.exp (-a)) ^ 4) :=
          mul_le_mul_of_nonneg_left
            (sum_nat_cube_mul_pow_le (Real.exp (-a)) (Real.exp_pos _).le
              (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha0)) N) (by norm_num)
      _ ≤ 9216 * (18 / a ^ 4) := mul_le_mul_of_nonneg_left (g3_upper a ha0 ha1) (by norm_num)
      _ = 165888 / a ^ 4 := by ring
  have hsq1 : (1 : ℝ) ≤ (Real.log (1 / a) + 1) ^ 2 := by nlinarith
  have hpart2' : 165888 / a ^ 4 ≤ (165888 / a ^ 4) * (Real.log (1 / a) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq1 (by positivity : (0 : ℝ) ≤ 165888 / a ^ 4)
    linarith
  have htot : (1746 / a ^ 4) * (Real.log (1 / a) + 1) ^ 2 +
      (165888 / a ^ 4) * (Real.log (1 / a) + 1) ^ 2 ≤
      (200000 / a ^ 4) * (Real.log (1 / a) + 1) ^ 2 := by
    have hcoeff : (1746 + 165888 : ℝ) / a ^ 4 ≤ 200000 / a ^ 4 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ (Real.log (1 / a) + 1) ^ 2)
    linarith [show (1746 / a ^ 4) * (Real.log (1 / a) + 1) ^ 2 +
      (165888 / a ^ 4) * (Real.log (1 / a) + 1) ^ 2 =
      (1746 + 165888 : ℝ) / a ^ 4 * (Real.log (1 / a) + 1) ^ 2 by ring]
  linarith

noncomputable def F_inf (t : ℝ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) * (tau3 m : ℝ) * Real.log (1 + Real.exp (-t * (m : ℝ)))

noncomputable def mu_inf (t : ℝ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) ^ 2 * (tau3 m : ℝ) * (Real.exp (-t * (m : ℝ)) / (1 + Real.exp (-t * (m : ℝ))))

lemma F_inf_summable (t : ℝ) (ht : 0 < t) :
    Summable (fun m : ℕ => (m : ℝ) * (tau3 m : ℝ) * Real.log (1 + Real.exp (-t * (m : ℝ)))) := by
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Real.exp_pos (-t * m)])))
    (fun m => ?_) (S3_summable t ht)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := Real.log_le_sub_one_of_pos (by linarith [Real.exp_pos (-t * m)] : 0 < 1 + Real.exp (-t * m))
  linarith

lemma mu_inf_summable (t : ℝ) (ht : 0 < t) :
    Summable (fun m : ℕ => (m : ℝ) ^ 2 * (tau3 m : ℝ) *
      (Real.exp (-t * (m : ℝ)) / (1 + Real.exp (-t * (m : ℝ))))) := by
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (T3_summable t ht)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-t * m)])

lemma tendsto_log_inv_nhdsGT_zero :
    Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun t : ℝ => (1 : ℝ) / t) (𝓝[>] 0) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  exact Real.tendsto_log_atTop.comp h1

lemma tendsto_S3_div (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun t : ℝ => S3 ((r : ℝ) * t) / ((Real.log (1 / t)) ^ 2 / t ^ 2))
      (𝓝[>] 0) (nhds (1 / (2 * (r : ℝ) ^ 2))) := by
  have hr0 : (0 : ℝ) < r := by positivity
  have hL : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop := tendsto_log_inv_nhdsGT_zero
  have hinvL : Tendsto (fun t : ℝ => 1 / Real.log (1 / t)) (𝓝[>] 0) (nhds 0) :=
    tendsto_const_nhds.div_atTop hL
  have hratio : Tendsto (fun t : ℝ => 1 - Real.log (r : ℝ) / Real.log (1 / t)) (𝓝[>] 0) (nhds 1) := by
    have h0 : Tendsto (fun t : ℝ => Real.log (r : ℝ) / Real.log (1 / t)) (𝓝[>] 0) (nhds 0) :=
      tendsto_const_nhds.div_atTop hL
    simpa [sub_zero] using tendsto_const_nhds.sub h0
  have hlo_t : Tendsto (fun t : ℝ => (1 / (r : ℝ) ^ 2) *
        ((1 / 2 : ℝ) * (1 - Real.log (r : ℝ) / Real.log (1 / t)) ^ 2 -
          (1 - Real.log (r : ℝ) / Real.log (1 / t)) * (1 / Real.log (1 / t)) -
          2 * (1 / Real.log (1 / t)) ^ 2))
      (𝓝[>] 0) (nhds (1 / (2 * (r : ℝ) ^ 2))) := by
    have h := (((hratio.pow 2).const_mul (1 / 2 : ℝ)).sub (hratio.mul hinvL)).sub
      ((hinvL.pow 2).const_mul 2) |>.const_mul (1 / (r : ℝ) ^ 2)
    have hval : (1 / (r : ℝ) ^ 2) * ((1 / 2 : ℝ) * 1 ^ 2 - 1 * 0 - 2 * 0 ^ 2) =
        1 / (2 * (r : ℝ) ^ 2) := by ring
    rwa [hval] at h
  have hhi_t : Tendsto (fun t : ℝ => (1 / (r : ℝ) ^ 2) *
        ((1 / 2 : ℝ) * (1 - Real.log (r : ℝ) / Real.log (1 / t)) ^ 2 +
          6 * ((1 - Real.log (r : ℝ) / Real.log (1 / t)) * (1 / Real.log (1 / t))) +
          22 * (1 / Real.log (1 / t)) ^ 2))
      (𝓝[>] 0) (nhds (1 / (2 * (r : ℝ) ^ 2))) := by
    have h := (((hratio.pow 2).const_mul (1 / 2 : ℝ)).add ((hratio.mul hinvL).const_mul 6)).add
      ((hinvL.pow 2).const_mul 22) |>.const_mul (1 / (r : ℝ) ^ 2)
    have hval : (1 / (r : ℝ) ^ 2) * ((1 / 2 : ℝ) * 1 ^ 2 + 6 * (1 * 0) + 22 * 0 ^ 2) =
        1 / (2 * (r : ℝ) ^ 2) := by ring
    rwa [hval] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < min (1 / (r : ℝ)) (1 / 2) := by
      have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < min (1 / (r : ℝ)) (1 / 2) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by positivity) (by norm_num)))
      exact h1.and h2
    filter_upwards [hev] with t ⟨ht0, htlt⟩
    have hrt0 : 0 < (r : ℝ) * t := by positivity
    have hrt1 : (r : ℝ) * t ≤ 1 := by
      have : t ≤ 1 / (r : ℝ) := le_of_lt (lt_of_lt_of_le htlt (min_le_left _ _))
      rwa [le_div_iff₀ hr0, mul_comm] at this
    have hLpos : 0 < Real.log (1 / t) := by
      have ht2 : t < 1 / 2 := lt_of_lt_of_le htlt (min_le_right _ _)
      exact Real.log_pos (by rw [one_lt_div ht0]; linarith)
    have hlog : Real.log (1 / ((r : ℝ) * t)) = Real.log (1 / t) - Real.log (r : ℝ) := by
      rw [show 1 / ((r : ℝ) * t) = (1 / t) / (r : ℝ) by ring,
        Real.log_div (by positivity) hr0.ne']
    have hlo := S3_lower ((r : ℝ) * t) hrt0 hrt1
    rw [hlog] at hlo
    have hden : 0 < (Real.log (1 / t)) ^ 2 / t ^ 2 := by positivity
    rw [le_div_iff₀ hden]
    have halg : (1 / (r : ℝ) ^ 2) *
        ((1 / 2 : ℝ) * (1 - Real.log (r : ℝ) / Real.log (1 / t)) ^ 2 -
          (1 - Real.log (r : ℝ) / Real.log (1 / t)) * (1 / Real.log (1 / t)) -
          2 * (1 / Real.log (1 / t)) ^ 2) * ((Real.log (1 / t)) ^ 2 / t ^ 2) =
        (1 / ((r : ℝ) * t) ^ 2) *
          ((1 / 2 : ℝ) * (Real.log (1 / t) - Real.log (r : ℝ)) ^ 2 -
            (Real.log (1 / t) - Real.log (r : ℝ)) - 2) := by
      field_simp [hr0.ne', ht0.ne', hLpos.ne']
    linarith
  · have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < min (1 / (r : ℝ)) (1 / 2) := by
      have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < min (1 / (r : ℝ)) (1 / 2) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by positivity) (by norm_num)))
      exact h1.and h2
    filter_upwards [hev] with t ⟨ht0, htlt⟩
    have hrt0 : 0 < (r : ℝ) * t := by positivity
    have hrt1 : (r : ℝ) * t ≤ 1 := by
      have : t ≤ 1 / (r : ℝ) := le_of_lt (lt_of_lt_of_le htlt (min_le_left _ _))
      rwa [le_div_iff₀ hr0, mul_comm] at this
    have hLpos : 0 < Real.log (1 / t) := by
      have ht2 : t < 1 / 2 := lt_of_lt_of_le htlt (min_le_right _ _)
      exact Real.log_pos (by rw [one_lt_div ht0]; linarith)
    have hlog : Real.log (1 / ((r : ℝ) * t)) = Real.log (1 / t) - Real.log (r : ℝ) := by
      rw [show 1 / ((r : ℝ) * t) = (1 / t) / (r : ℝ) by ring,
        Real.log_div (by positivity) hr0.ne']
    have hhi := (S3_summable_and_upper ((r : ℝ) * t) hrt0 hrt1).2
    rw [hlog] at hhi
    have hden : 0 < (Real.log (1 / t)) ^ 2 / t ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    have halg : (1 / (r : ℝ) ^ 2) *
        ((1 / 2 : ℝ) * (1 - Real.log (r : ℝ) / Real.log (1 / t)) ^ 2 +
          6 * ((1 - Real.log (r : ℝ) / Real.log (1 / t)) * (1 / Real.log (1 / t))) +
          22 * (1 / Real.log (1 / t)) ^ 2) * ((Real.log (1 / t)) ^ 2 / t ^ 2) =
        (1 / ((r : ℝ) * t) ^ 2) *
          ((1 / 2 : ℝ) * (Real.log (1 / t) - Real.log (r : ℝ)) ^ 2 +
            6 * (Real.log (1 / t) - Real.log (r : ℝ)) + 22) := by
      field_simp [hr0.ne', ht0.ne', hLpos.ne']
    linarith

lemma tendsto_T3_div (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun t : ℝ => T3 ((r : ℝ) * t) / ((Real.log (1 / t)) ^ 2 / t ^ 3))
      (𝓝[>] 0) (nhds (1 / (r : ℝ) ^ 3)) := by
  have hr0 : (0 : ℝ) < r := by positivity
  have hL : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop := tendsto_log_inv_nhdsGT_zero
  have hinvL : Tendsto (fun t : ℝ => 1 / Real.log (1 / t)) (𝓝[>] 0) (nhds 0) :=
    tendsto_const_nhds.div_atTop hL
  have hratio : Tendsto (fun t : ℝ => 1 - Real.log (r : ℝ) / Real.log (1 / t)) (𝓝[>] 0) (nhds 1) := by
    have h0 : Tendsto (fun t : ℝ => Real.log (r : ℝ) / Real.log (1 / t)) (𝓝[>] 0) (nhds 0) :=
      tendsto_const_nhds.div_atTop hL
    simpa [sub_zero] using tendsto_const_nhds.sub h0
  have hlo_t : Tendsto (fun t : ℝ => (1 / (r : ℝ) ^ 3) *
        ((1 - Real.log (r : ℝ) / Real.log (1 / t)) ^ 2 -
          3 * ((1 - Real.log (r : ℝ) / Real.log (1 / t)) * (1 / Real.log (1 / t))) -
          4 * (1 / Real.log (1 / t)) ^ 2))
      (𝓝[>] 0) (nhds (1 / (r : ℝ) ^ 3)) := by
    have h := ((hratio.pow 2).sub ((hratio.mul hinvL).const_mul 3)).sub
      ((hinvL.pow 2).const_mul 4) |>.const_mul (1 / (r : ℝ) ^ 3)
    have hval : (1 / (r : ℝ) ^ 3) * (1 ^ 2 - 3 * (1 * 0) - 4 * 0 ^ 2) = 1 / (r : ℝ) ^ 3 := by ring
    rwa [hval] at h
  have hhi_t : Tendsto (fun t : ℝ => (1 / (r : ℝ) ^ 3) *
        ((1 - Real.log (r : ℝ) / Real.log (1 / t)) ^ 2 +
          53 * ((1 - Real.log (r : ℝ) / Real.log (1 / t)) * (1 / Real.log (1 / t))) +
          821 * (1 / Real.log (1 / t)) ^ 2))
      (𝓝[>] 0) (nhds (1 / (r : ℝ) ^ 3)) := by
    have h := ((hratio.pow 2).add ((hratio.mul hinvL).const_mul 53)).add
      ((hinvL.pow 2).const_mul 821) |>.const_mul (1 / (r : ℝ) ^ 3)
    have hval : (1 / (r : ℝ) ^ 3) * (1 ^ 2 + 53 * (1 * 0) + 821 * 0 ^ 2) = 1 / (r : ℝ) ^ 3 := by ring
    rwa [hval] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < min (1 / (r : ℝ)) (1 / 2) := by
      have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < min (1 / (r : ℝ)) (1 / 2) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by positivity) (by norm_num)))
      exact h1.and h2
    filter_upwards [hev] with t ⟨ht0, htlt⟩
    have hrt0 : 0 < (r : ℝ) * t := by positivity
    have hrt1 : (r : ℝ) * t ≤ 1 := by
      have : t ≤ 1 / (r : ℝ) := le_of_lt (lt_of_lt_of_le htlt (min_le_left _ _))
      rwa [le_div_iff₀ hr0, mul_comm] at this
    have hLpos : 0 < Real.log (1 / t) := by
      have ht2 : t < 1 / 2 := lt_of_lt_of_le htlt (min_le_right _ _)
      exact Real.log_pos (by rw [one_lt_div ht0]; linarith)
    have hlog : Real.log (1 / ((r : ℝ) * t)) = Real.log (1 / t) - Real.log (r : ℝ) := by
      rw [show 1 / ((r : ℝ) * t) = (1 / t) / (r : ℝ) by ring,
        Real.log_div (by positivity) hr0.ne']
    have hlo := T3_lower ((r : ℝ) * t) hrt0 hrt1
    rw [hlog] at hlo
    have hden : 0 < (Real.log (1 / t)) ^ 2 / t ^ 3 := by positivity
    rw [le_div_iff₀ hden]
    have halg : (1 / (r : ℝ) ^ 3) *
        ((1 - Real.log (r : ℝ) / Real.log (1 / t)) ^ 2 -
          3 * ((1 - Real.log (r : ℝ) / Real.log (1 / t)) * (1 / Real.log (1 / t))) -
          4 * (1 / Real.log (1 / t)) ^ 2) * ((Real.log (1 / t)) ^ 2 / t ^ 3) =
        (1 / ((r : ℝ) * t) ^ 3) *
          ((Real.log (1 / t) - Real.log (r : ℝ)) ^ 2 -
            3 * (Real.log (1 / t) - Real.log (r : ℝ)) - 4) := by
      field_simp [hr0.ne', ht0.ne', hLpos.ne']
    linarith
  · have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < min (1 / (r : ℝ)) (1 / 2) := by
      have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < min (1 / (r : ℝ)) (1 / 2) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by positivity) (by norm_num)))
      exact h1.and h2
    filter_upwards [hev] with t ⟨ht0, htlt⟩
    have hrt0 : 0 < (r : ℝ) * t := by positivity
    have hrt1 : (r : ℝ) * t ≤ 1 := by
      have : t ≤ 1 / (r : ℝ) := le_of_lt (lt_of_lt_of_le htlt (min_le_left _ _))
      rwa [le_div_iff₀ hr0, mul_comm] at this
    have hLpos : 0 < Real.log (1 / t) := by
      have ht2 : t < 1 / 2 := lt_of_lt_of_le htlt (min_le_right _ _)
      exact Real.log_pos (by rw [one_lt_div ht0]; linarith)
    have hlog : Real.log (1 / ((r : ℝ) * t)) = Real.log (1 / t) - Real.log (r : ℝ) := by
      rw [show 1 / ((r : ℝ) * t) = (1 / t) / (r : ℝ) by ring,
        Real.log_div (by positivity) hr0.ne']
    have hhi := (T3_summable_and_upper ((r : ℝ) * t) hrt0 hrt1).2
    rw [hlog] at hhi
    have hden : 0 < (Real.log (1 / t)) ^ 2 / t ^ 3 := by positivity
    rw [div_le_iff₀ hden]
    have halg : (1 / (r : ℝ) ^ 3) *
        ((1 - Real.log (r : ℝ) / Real.log (1 / t)) ^ 2 +
          53 * ((1 - Real.log (r : ℝ) / Real.log (1 / t)) * (1 / Real.log (1 / t))) +
          821 * (1 / Real.log (1 / t)) ^ 2) * ((Real.log (1 / t)) ^ 2 / t ^ 3) =
        (1 / ((r : ℝ) * t) ^ 3) *
          ((Real.log (1 / t) - Real.log (r : ℝ)) ^ 2 +
            53 * (Real.log (1 / t) - Real.log (r : ℝ)) + 821) := by
      field_simp [hr0.ne', ht0.ne', hLpos.ne']
    linarith

lemma F_inf_alt_bounds (K : ℕ) (t : ℝ) (ht : 0 < t) :
    (∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) / (r : ℝ) * S3 ((r : ℝ) * t)) ≤ F_inf t ∧
    F_inf t ≤ ∑ r ∈ Finset.Icc 1 (2 * K + 1), (-1 : ℝ) ^ (r - 1) / (r : ℝ) * S3 ((r : ℝ) * t) := by
  have hsum_r : ∀ r ∈ Finset.Icc 1 (2 * K + 1),
      Summable (fun m : ℕ => (-1 : ℝ) ^ (r - 1) / (r : ℝ) *
        ((m : ℝ) * (tau3 m : ℝ) * Real.exp (-((r : ℝ) * t) * (m : ℝ)))) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    exact (S3_summable ((r : ℝ) * t) (by positivity)).mul_left _
  have hFsum := F_inf_summable t ht
  constructor
  · have heq : ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) / (r : ℝ) * S3 ((r : ℝ) * t) =
        ∑' m : ℕ, ∑ r ∈ Finset.Icc 1 (2 * K),
          (-1 : ℝ) ^ (r - 1) / (r : ℝ) *
            ((m : ℝ) * (tau3 m : ℝ) * Real.exp (-((r : ℝ) * t) * (m : ℝ))) := by
      rw [Summable.tsum_finsetSum (fun r hr => hsum_r r (Finset.Icc_subset_Icc_right (by omega) hr))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [tsum_mul_left]; rfl
    rw [heq]
    refine Summable.tsum_le_tsum (fun m => ?_)
      (summable_sum fun r hr => hsum_r r (Finset.Icc_subset_Icc_right (by omega) hr)) hFsum
    have hlog := log_alt_even_le K (Real.exp (-t * (m : ℝ))) (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (m : ℝ) * (tau3 m : ℝ))
    rw [Finset.mul_sum] at hmul
    refine le_trans (le_of_eq ?_) hmul
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Real.exp_nat_mul]; ring_nf
  · have heq : ∑ r ∈ Finset.Icc 1 (2 * K + 1), (-1 : ℝ) ^ (r - 1) / (r : ℝ) * S3 ((r : ℝ) * t) =
        ∑' m : ℕ, ∑ r ∈ Finset.Icc 1 (2 * K + 1),
          (-1 : ℝ) ^ (r - 1) / (r : ℝ) *
            ((m : ℝ) * (tau3 m : ℝ) * Real.exp (-((r : ℝ) * t) * (m : ℝ))) := by
      rw [Summable.tsum_finsetSum hsum_r]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [tsum_mul_left]; rfl
    rw [heq]
    refine Summable.tsum_le_tsum (fun m => ?_) hFsum (summable_sum hsum_r)
    have hlog := log_alt_odd_ge K (Real.exp (-t * (m : ℝ))) (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (m : ℝ) * (tau3 m : ℝ))
    rw [Finset.mul_sum] at hmul
    refine le_trans hmul (le_of_eq ?_)
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Real.exp_nat_mul]; ring_nf

lemma mu_inf_alt_bounds (K : ℕ) (t : ℝ) (ht : 0 < t) :
    (∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) * T3 ((r : ℝ) * t)) ≤ mu_inf t ∧
    mu_inf t ≤ ∑ r ∈ Finset.Icc 1 (2 * K + 1), (-1 : ℝ) ^ (r - 1) * T3 ((r : ℝ) * t) := by
  have hsum_r : ∀ r ∈ Finset.Icc 1 (2 * K + 1),
      Summable (fun m : ℕ => (-1 : ℝ) ^ (r - 1) *
        ((m : ℝ) ^ 2 * (tau3 m : ℝ) * Real.exp (-((r : ℝ) * t) * (m : ℝ)))) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    exact (T3_summable ((r : ℝ) * t) (by positivity)).mul_left _
  have hmsum := mu_inf_summable t ht
  constructor
  · have heq : ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) * T3 ((r : ℝ) * t) =
        ∑' m : ℕ, ∑ r ∈ Finset.Icc 1 (2 * K),
          (-1 : ℝ) ^ (r - 1) *
            ((m : ℝ) ^ 2 * (tau3 m : ℝ) * Real.exp (-((r : ℝ) * t) * (m : ℝ))) := by
      rw [Summable.tsum_finsetSum (fun r hr => hsum_r r (Finset.Icc_subset_Icc_right (by omega) hr))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [tsum_mul_left]; rfl
    rw [heq]
    refine Summable.tsum_le_tsum (fun m => ?_)
      (summable_sum fun r hr => hsum_r r (Finset.Icc_subset_Icc_right (by omega) hr)) hmsum
    have hgeom := geom_alt_even_le K (Real.exp (-t * (m : ℝ))) (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ (m : ℝ) ^ 2 * (tau3 m : ℝ))
    rw [Finset.mul_sum] at hmul
    refine le_trans (le_of_eq ?_) hmul
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Real.exp_nat_mul]; ring_nf
  · have heq : ∑ r ∈ Finset.Icc 1 (2 * K + 1), (-1 : ℝ) ^ (r - 1) * T3 ((r : ℝ) * t) =
        ∑' m : ℕ, ∑ r ∈ Finset.Icc 1 (2 * K + 1),
          (-1 : ℝ) ^ (r - 1) *
            ((m : ℝ) ^ 2 * (tau3 m : ℝ) * Real.exp (-((r : ℝ) * t) * (m : ℝ))) := by
      rw [Summable.tsum_finsetSum hsum_r]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [tsum_mul_left]; rfl
    rw [heq]
    refine Summable.tsum_le_tsum (fun m => ?_) hmsum (summable_sum hsum_r)
    have hgeom := geom_alt_odd_ge K (Real.exp (-t * (m : ℝ))) (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ (m : ℝ) ^ 2 * (tau3 m : ℝ))
    rw [Finset.mul_sum] at hmul
    refine le_trans hmul (le_of_eq ?_)
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Real.exp_nat_mul]; ring_nf

lemma tendsto_F_inf :
    Tendsto (fun t : ℝ => F_inf t / ((Real.log (1 / t)) ^ 2 / t ^ 2))
      (𝓝[>] 0) (nhds ((3 / 8 : ℝ) * zeta3)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev_even : ∀ᶠ K : ℕ in atTop, (3 / 8 : ℝ) * zeta3 - ε / 2 < (1 / 2 : ℝ) * alt3 (2 * K) := by
    have h := tendsto_alt3_even.const_mul (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * ((3 / 4 : ℝ) * zeta3) = (3 / 8 : ℝ) * zeta3 by ring] at h
    exact h.eventually (Ioi_mem_nhds (by linarith))
  have hev_odd : ∀ᶠ K : ℕ in atTop, (1 / 2 : ℝ) * alt3 (2 * K + 1) < (3 / 8 : ℝ) * zeta3 + ε / 2 := by
    have h := tendsto_alt3_odd.const_mul (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * ((3 / 4 : ℝ) * zeta3) = (3 / 8 : ℝ) * zeta3 by ring] at h
    exact h.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨K, hKlo, hKhi⟩ := (hev_even.and hev_odd).exists
  have hlo_t : Tendsto (fun t : ℝ => ∑ r ∈ Finset.Icc 1 (2 * K),
        ((-1 : ℝ) ^ (r - 1) / (r : ℝ)) * (S3 ((r : ℝ) * t) / ((Real.log (1 / t)) ^ 2 / t ^ 2)))
      (𝓝[>] 0) (nhds ((1 / 2 : ℝ) * alt3 (2 * K))) := by
    have h := tendsto_finsetSum (Finset.Icc 1 (2 * K)) fun r hr =>
      (tendsto_S3_div r (Finset.mem_Icc.mp hr).1).const_mul ((-1 : ℝ) ^ (r - 1) / (r : ℝ))
    have hval : ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) / (r : ℝ) * (1 / (2 * (r : ℝ) ^ 2)) =
        (1 / 2 : ℝ) * alt3 (2 * K) := by
      simp only [alt3, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    rwa [hval] at h
  have hhi_t : Tendsto (fun t : ℝ => ∑ r ∈ Finset.Icc 1 (2 * K + 1),
        ((-1 : ℝ) ^ (r - 1) / (r : ℝ)) * (S3 ((r : ℝ) * t) / ((Real.log (1 / t)) ^ 2 / t ^ 2)))
      (𝓝[>] 0) (nhds ((1 / 2 : ℝ) * alt3 (2 * K + 1))) := by
    have h := tendsto_finsetSum (Finset.Icc 1 (2 * K + 1)) fun r hr =>
      (tendsto_S3_div r (Finset.mem_Icc.mp hr).1).const_mul ((-1 : ℝ) ^ (r - 1) / (r : ℝ))
    have hval : ∑ r ∈ Finset.Icc 1 (2 * K + 1), (-1 : ℝ) ^ (r - 1) / (r : ℝ) * (1 / (2 * (r : ℝ) ^ 2)) =
        (1 / 2 : ℝ) * alt3 (2 * K + 1) := by
      simp only [alt3, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    rwa [hval] at h
  have h1 := hlo_t.eventually (Ioi_mem_nhds hKlo)
  have h2 := hhi_t.eventually (Iio_mem_nhds hKhi)
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 / 2 :=
    Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))
  filter_upwards [h1, h2, h3] with t htlo hthi ⟨ht0, ht2⟩
  have hLpos : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_lt_div ht0]; linarith)
  have hden : 0 < (Real.log (1 / t)) ^ 2 / t ^ 2 := by positivity
  obtain ⟨hFlo, hFhi⟩ := F_inf_alt_bounds K t ht0
  have hlo' : ∑ r ∈ Finset.Icc 1 (2 * K),
        ((-1 : ℝ) ^ (r - 1) / (r : ℝ)) * (S3 ((r : ℝ) * t) / ((Real.log (1 / t)) ^ 2 / t ^ 2)) ≤
      F_inf t / ((Real.log (1 / t)) ^ 2 / t ^ 2) := by
    have := div_le_div_of_nonneg_right hFlo hden.le
    rw [Finset.sum_div] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun r _ => by ring)) this
  have hhi' : F_inf t / ((Real.log (1 / t)) ^ 2 / t ^ 2) ≤
      ∑ r ∈ Finset.Icc 1 (2 * K + 1),
        ((-1 : ℝ) ^ (r - 1) / (r : ℝ)) * (S3 ((r : ℝ) * t) / ((Real.log (1 / t)) ^ 2 / t ^ 2)) := by
    have := div_le_div_of_nonneg_right hFhi hden.le
    rw [Finset.sum_div] at this
    refine le_trans this (le_of_eq (Finset.sum_congr rfl fun r _ => by ring))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma tendsto_mu_inf :
    Tendsto (fun t : ℝ => mu_inf t / ((Real.log (1 / t)) ^ 2 / t ^ 3))
      (𝓝[>] 0) (nhds ((3 / 4 : ℝ) * zeta3)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev_even : ∀ᶠ K : ℕ in atTop, (3 / 4 : ℝ) * zeta3 - ε / 2 < alt3 (2 * K) :=
    tendsto_alt3_even.eventually (Ioi_mem_nhds (by linarith))
  have hev_odd : ∀ᶠ K : ℕ in atTop, alt3 (2 * K + 1) < (3 / 4 : ℝ) * zeta3 + ε / 2 :=
    tendsto_alt3_odd.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨K, hKlo, hKhi⟩ := (hev_even.and hev_odd).exists
  have hlo_t : Tendsto (fun t : ℝ => ∑ r ∈ Finset.Icc 1 (2 * K),
        (-1 : ℝ) ^ (r - 1) * (T3 ((r : ℝ) * t) / ((Real.log (1 / t)) ^ 2 / t ^ 3)))
      (𝓝[>] 0) (nhds (alt3 (2 * K))) := by
    have h := tendsto_finsetSum (Finset.Icc 1 (2 * K)) fun r hr =>
      (tendsto_T3_div r (Finset.mem_Icc.mp hr).1).const_mul ((-1 : ℝ) ^ (r - 1))
    have hval : ∑ r ∈ Finset.Icc 1 (2 * K), (-1 : ℝ) ^ (r - 1) * (1 / (r : ℝ) ^ 3) = alt3 (2 * K) := by
      simp only [alt3]; refine Finset.sum_congr rfl fun r _ => by ring
    rwa [hval] at h
  have hhi_t : Tendsto (fun t : ℝ => ∑ r ∈ Finset.Icc 1 (2 * K + 1),
        (-1 : ℝ) ^ (r - 1) * (T3 ((r : ℝ) * t) / ((Real.log (1 / t)) ^ 2 / t ^ 3)))
      (𝓝[>] 0) (nhds (alt3 (2 * K + 1))) := by
    have h := tendsto_finsetSum (Finset.Icc 1 (2 * K + 1)) fun r hr =>
      (tendsto_T3_div r (Finset.mem_Icc.mp hr).1).const_mul ((-1 : ℝ) ^ (r - 1))
    have hval : ∑ r ∈ Finset.Icc 1 (2 * K + 1), (-1 : ℝ) ^ (r - 1) * (1 / (r : ℝ) ^ 3) =
        alt3 (2 * K + 1) := by
      simp only [alt3]; refine Finset.sum_congr rfl fun r _ => by ring
    rwa [hval] at h
  have h1 := hlo_t.eventually (Ioi_mem_nhds hKlo)
  have h2 := hhi_t.eventually (Iio_mem_nhds hKhi)
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 / 2 :=
    Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))
  filter_upwards [h1, h2, h3] with t htlo hthi ⟨ht0, ht2⟩
  have hLpos : 0 < Real.log (1 / t) := Real.log_pos (by rw [one_lt_div ht0]; linarith)
  have hden : 0 < (Real.log (1 / t)) ^ 2 / t ^ 3 := by positivity
  obtain ⟨hmlo, hmhi⟩ := mu_inf_alt_bounds K t ht0
  have hlo' : ∑ r ∈ Finset.Icc 1 (2 * K),
        (-1 : ℝ) ^ (r - 1) * (T3 ((r : ℝ) * t) / ((Real.log (1 / t)) ^ 2 / t ^ 3)) ≤
      mu_inf t / ((Real.log (1 / t)) ^ 2 / t ^ 3) := by
    have := div_le_div_of_nonneg_right hmlo hden.le
    rw [Finset.sum_div] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun r _ => by ring)) this
  have hhi' : mu_inf t / ((Real.log (1 / t)) ^ 2 / t ^ 3) ≤
      ∑ r ∈ Finset.Icc 1 (2 * K + 1),
        (-1 : ℝ) ^ (r - 1) * (T3 ((r : ℝ) * t) / ((Real.log (1 / t)) ^ 2 / t ^ 3)) := by
    have := div_le_div_of_nonneg_right hmhi hden.le
    rw [Finset.sum_div] at this
    refine le_trans this (le_of_eq (Finset.sum_congr rfl fun r _ => by ring))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Part 8: Greedy Subset-Sum, Polynomial Chebyshev, and Upper/Lower `a n` bounds -/

noncomputable def Q_poly (K : ℕ) : Polynomial ℕ :=
  ∏ m ∈ Finset.Icc 1 K, (1 + (Polynomial.X : Polynomial ℕ) ^ m) ^ (m * tau3 m)

noncomputable def R_poly (K n : ℕ) : Polynomial ℕ :=
  ∏ m ∈ Finset.Icc (K + 1) n, (1 + (Polynomial.X : Polynomial ℕ) ^ m) ^ (m * tau3 m)

def S_cap (K : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 K, m ^ 2 * tau3 m

lemma coeff_mul_one_add_X_pow (P : Polynomial ℕ) (m r : ℕ) :
    (P * (1 + (Polynomial.X : Polynomial ℕ) ^ m)).coeff r =
      P.coeff r + if m ≤ r then P.coeff (r - m) else 0 := by
  rw [mul_add, mul_one, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow']

lemma greedy_step_one (P : Polynomial ℕ) (S m : ℕ)
    (hP : ∀ r ≤ S, 1 ≤ P.coeff r) (hm : m ≤ S + 1) :
    ∀ r ≤ S + m, 1 ≤ (P * (1 + (Polynomial.X : Polynomial ℕ) ^ m)).coeff r := by
  intro r hr
  rw [coeff_mul_one_add_X_pow]
  by_cases hrs : r ≤ S
  · exact le_trans (hP r hrs) (Nat.le_add_right _ _)
  · have hmr : m ≤ r := by omega
    have hrm : r - m ≤ S := by omega
    rw [if_pos hmr]
    exact le_trans (hP (r - m) hrm) (Nat.le_add_left _ _)

lemma greedy_step_pow (P : Polynomial ℕ) (S m k : ℕ)
    (hP : ∀ r ≤ S, 1 ≤ P.coeff r) (hm : m ≤ S + 1) :
    ∀ r ≤ S + k * m, 1 ≤ (P * (1 + (Polynomial.X : Polynomial ℕ) ^ m) ^ k).coeff r := by
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    intro r hr
    rw [pow_succ, ← mul_assoc]
    have hm' : m ≤ S + k * m + 1 := by omega
    have hr' : r ≤ (S + k * m) + m := by linarith
    exact greedy_step_one _ (S + k * m) m ih hm' r hr'

lemma le_S_cap (K : ℕ) : K ≤ S_cap K := by
  calc K = ∑ _m ∈ Finset.Icc 1 K, 1 := by simp
    _ ≤ ∑ m ∈ Finset.Icc 1 K, m ^ 2 * tau3 m := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have ht1 : 1 ≤ tau3 m := tau3_pos m hm1
        have hsq : 1 ≤ m ^ 2 := by nlinarith
        exact Nat.mul_le_mul hsq ht1

lemma greedy_Q_poly (K : ℕ) : ∀ r ≤ S_cap K, 1 ≤ (Q_poly K).coeff r := by
  induction K with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by simp [S_cap] at hr; omega
    subst hr0
    simp [Q_poly]
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
    have hQ : Q_poly (K + 1) =
        Q_poly K * (1 + (Polynomial.X : Polynomial ℕ) ^ (K + 1)) ^ ((K + 1) * tau3 (K + 1)) := by
      simp only [Q_poly, hIcc, Finset.prod_insert hnot, mul_comm]
    have hS : S_cap (K + 1) = S_cap K + ((K + 1) * tau3 (K + 1)) * (K + 1) := by
      simp only [S_cap, hIcc, Finset.sum_insert hnot]
      ring
    rw [hQ, hS]
    exact greedy_step_pow (Q_poly K) (S_cap K) (K + 1) ((K + 1) * tau3 (K + 1)) ih
      (Nat.add_le_add_right (le_S_cap K) 1)

lemma a_pos (n : ℕ) : 1 ≤ a n := by
  change 1 ≤ (Q_poly n).coeff n
  exact greedy_Q_poly n n (le_S_cap n)

lemma S_cap_lower (K : ℕ) (hK : 1 ≤ K) : (K : ℝ) ^ 3 / 8 ≤ (S_cap K : ℝ) := by
  have hsub : Finset.Icc (K / 2 + 1) K ⊆ Finset.Icc 1 K := by
    intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
  have h1 : ∑ m ∈ Finset.Icc (K / 2 + 1) K, ((K : ℝ) ^ 2 / 4) ≤ (S_cap K : ℝ) := by
    simp only [S_cap, Nat.cast_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
    refine Finset.sum_le_sum fun m hm => ?_
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hmlo : (K : ℝ) / 2 ≤ (m : ℝ) := by
      have : K ≤ 2 * m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hcast : (K : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast this
      linarith
    have htau : (1 : ℝ) ≤ (tau3 m : ℝ) := by exact_mod_cast tau3_pos m hm1
    have hsq : (K : ℝ) ^ 2 / 4 ≤ (m : ℝ) ^ 2 := by
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := by positivity
      nlinarith
    push_cast
    nlinarith
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
  have hcnt : (K : ℝ) / 2 ≤ ((K + 1 - (K / 2 + 1) : ℕ) : ℝ) := by
    have : K ≤ 2 * (K + 1 - (K / 2 + 1)) := by omega
    have hcast : (K : ℝ) ≤ 2 * ((K + 1 - (K / 2 + 1) : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h2 : (K : ℝ) ^ 3 / 8 ≤ ((K + 1 - (K / 2 + 1) : ℕ) : ℝ) * ((K : ℝ) ^ 2 / 4) := by
    have := mul_le_mul_of_nonneg_right hcnt (by positivity : 0 ≤ (K : ℝ) ^ 2 / 4)
    linarith [show (K : ℝ) / 2 * ((K : ℝ) ^ 2 / 4) = (K : ℝ) ^ 3 / 8 by ring]
  linarith

lemma S_cap_upper (K : ℕ) (hK : 1 ≤ K) :
    (S_cap K : ℝ) ≤ (K : ℝ) ^ 3 * (Real.log (K : ℝ) + 1) ^ 2 := by
  have h1 : (S_cap K : ℝ) ≤ (K : ℝ) ^ 2 * ∑ m ∈ Finset.Icc 1 K, (tau3 m : ℝ) := by
    simp only [S_cap, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hmK : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
    push_cast
    have hsq : (m : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  have h2 := sum_tau3_le_mul_Hsum_sq K
  have hH := Hsum_le_log_add_one K hK
  have hH0 : 0 ≤ Hsum K := Finset.sum_nonneg fun _ _ => by positivity
  have hHsq : (Hsum K) ^ 2 ≤ (Real.log (K : ℝ) + 1) ^ 2 := by nlinarith
  have h3 : (K : ℝ) * (Hsum K) ^ 2 ≤ (K : ℝ) * (Real.log (K : ℝ) + 1) ^ 2 :=
    mul_le_mul_of_nonneg_left hHsq (by positivity)
  have h4 := mul_le_mul_of_nonneg_left (le_trans h2 h3) (by positivity : 0 ≤ (K : ℝ) ^ 2)
  linarith [show (K : ℝ) ^ 2 * ((K : ℝ) * (Real.log (K : ℝ) + 1) ^ 2) =
    (K : ℝ) ^ 3 * (Real.log (K : ℝ) + 1) ^ 2 by ring]

lemma sum_m_tau3_upper (K : ℕ) (hK : 1 ≤ K) :
    ∑ m ∈ Finset.Icc 1 K, (m : ℝ) * (tau3 m : ℝ) ≤ (K : ℝ) ^ 2 * (Real.log (K : ℝ) + 1) ^ 2 := by
  have h1 : ∑ m ∈ Finset.Icc 1 K, (m : ℝ) * (tau3 m : ℝ) ≤
      (K : ℝ) * ∑ m ∈ Finset.Icc 1 K, (tau3 m : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hmK : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
    exact mul_le_mul_of_nonneg_right hmK (by positivity)
  have h2 := sum_tau3_le_mul_Hsum_sq K
  have hH := Hsum_le_log_add_one K hK
  have hH0 : 0 ≤ Hsum K := Finset.sum_nonneg fun _ _ => by positivity
  have hHsq : (Hsum K) ^ 2 ≤ (Real.log (K : ℝ) + 1) ^ 2 := by nlinarith
  have h3 : (K : ℝ) * (Hsum K) ^ 2 ≤ (K : ℝ) * (Real.log (K : ℝ) + 1) ^ 2 :=
    mul_le_mul_of_nonneg_left hHsq (by positivity)
  have h4 := mul_le_mul_of_nonneg_left (le_trans h2 h3) (by positivity : 0 ≤ (K : ℝ))
  linarith [show (K : ℝ) * ((K : ℝ) * (Real.log (K : ℝ) + 1) ^ 2) =
    (K : ℝ) ^ 2 * (Real.log (K : ℝ) + 1) ^ 2 by ring]

lemma Q_mul_R_eq (K n : ℕ) (hKn : K ≤ n) :
    Q_poly K * R_poly K n =
      ∏ m ∈ Finset.Icc 1 n, (1 + (Polynomial.X : Polynomial ℕ) ^ m) ^ (m * tau3 m) := by
  simp only [Q_poly, R_poly]
  rw [← Finset.prod_union]
  · congr 1
    ext m
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  · rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Icc] at hm1 hm2
    omega

lemma eval_prod_poly (s : Finset ℕ) (D : ℕ)
    (hD : (∏ m ∈ s, (1 + (Polynomial.X : Polynomial ℕ) ^ m) ^ (m * tau3 m)).natDegree < D + 1)
    (t : ℝ) :
    ∑ j ∈ Finset.range (D + 1),
        (((∏ m ∈ s, (1 + (Polynomial.X : Polynomial ℕ) ^ m) ^ (m * tau3 m)).coeff j : ℕ) : ℝ) *
          Real.exp (-(j : ℝ) * t) =
      ∏ m ∈ s, (1 + Real.exp (-(m : ℝ) * t)) ^ (m * tau3 m) := by
  set P : Polynomial ℕ := ∏ m ∈ s, (1 + (Polynomial.X : Polynomial ℕ) ^ m) ^ (m * tau3 m)
  have hmap_deg : (P.map (Nat.castRingHom ℝ)).natDegree < D + 1 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le hD
  have heval1 : Polynomial.eval (Real.exp (-t)) (P.map (Nat.castRingHom ℝ)) =
      ∑ j ∈ Finset.range (D + 1), ((P.coeff j : ℕ) : ℝ) * Real.exp (-(j : ℝ) * t) := by
    rw [Polynomial.eval_eq_sum_range' hmap_deg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map, eq_natCast, ← Real.exp_nat_mul]
    ring_nf
  have heval2 : Polynomial.eval (Real.exp (-t)) (P.map (Nat.castRingHom ℝ)) =
      ∏ m ∈ s, (1 + Real.exp (-(m : ℝ) * t)) ^ (m * tau3 m) := by
    dsimp [P]
    rw [Polynomial.map_prod, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [Polynomial.map_pow, Polynomial.eval_pow, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, ← Real.exp_nat_mul]
    ring_nf
  rw [← heval1, heval2]

noncomputable def F_fin (K n : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (K + 1) n, (m : ℝ) * (tau3 m : ℝ) * Real.log (1 + Real.exp (-(m : ℝ) * t))

noncomputable def mu_fin (K n : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (K + 1) n, (m : ℝ) ^ 2 * (tau3 m : ℝ) *
    (Real.exp (-(m : ℝ) * t) / (1 + Real.exp (-(m : ℝ) * t)))

noncomputable def var_fin (K n : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (K + 1) n, (m : ℝ) ^ 3 * (tau3 m : ℝ) *
    (Real.exp (-(m : ℝ) * t) / (1 + Real.exp (-(m : ℝ) * t)) ^ 2)

lemma hasDerivAt_F_fin (K n : ℕ) (t : ℝ) :
    HasDerivAt (F_fin K n) (-mu_fin K n t) t := by
  unfold F_fin mu_fin
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun m _ => ?_
  have hpos : 0 < 1 + Real.exp (-(m : ℝ) * t) := by linarith [Real.exp_pos (-(m : ℝ) * t)]
  have hexp : HasDerivAt (fun x => Real.exp (-(m : ℝ) * x))
      (Real.exp (-(m : ℝ) * t) * (-(m : ℝ))) t := by
    have := ((hasDerivAt_id t).const_mul (-(m : ℝ))).exp
    simpa [mul_comm] using this
  have hlog : HasDerivAt (fun x => Real.log (1 + Real.exp (-(m : ℝ) * x)))
      ((Real.exp (-(m : ℝ) * t) * (-(m : ℝ))) / (1 + Real.exp (-(m : ℝ) * t))) t :=
    (hexp.const_add 1).log hpos.ne'
  have hmul := hlog.const_mul ((m : ℝ) * (tau3 m : ℝ))
  have hval : (m : ℝ) * (tau3 m : ℝ) *
      ((Real.exp (-(m : ℝ) * t) * -(m : ℝ)) / (1 + Real.exp (-(m : ℝ) * t))) =
      -((m : ℝ) ^ 2 * (tau3 m : ℝ) *
        (Real.exp (-(m : ℝ) * t) / (1 + Real.exp (-(m : ℝ) * t)))) := by ring
  rwa [hval] at hmul

lemma hasDerivAt_neg_mu_fin (K n : ℕ) (t : ℝ) :
    HasDerivAt (fun x => -mu_fin K n x) (var_fin K n t) t := by
  have hfun : (fun x => -mu_fin K n x) =
      fun x => ∑ m ∈ Finset.Icc (K + 1) n,
        -((m : ℝ) ^ 2 * (tau3 m : ℝ) *
          (Real.exp (-(m : ℝ) * x) / (1 + Real.exp (-(m : ℝ) * x)))) := by
    funext x; simp [mu_fin, Finset.sum_neg_distrib]
  rw [hfun]
  unfold var_fin
  refine HasDerivAt.fun_sum fun m _ => ?_
  have hpos : 0 < 1 + Real.exp (-(m : ℝ) * t) := by linarith [Real.exp_pos (-(m : ℝ) * t)]
  have hexp : HasDerivAt (fun x => Real.exp (-(m : ℝ) * x))
      (Real.exp (-(m : ℝ) * t) * (-(m : ℝ))) t := by
    have := ((hasDerivAt_id t).const_mul (-(m : ℝ))).exp
    simpa [mul_comm] using this
  have hdiv := hexp.div (hexp.const_add 1) hpos.ne'
  have hmul := (hdiv.const_mul ((m : ℝ) ^ 2 * (tau3 m : ℝ))).neg
  have hval : -((m : ℝ) ^ 2 * (tau3 m : ℝ) *
      ((Real.exp (-(m : ℝ) * t) * -(m : ℝ) * (1 + Real.exp (-(m : ℝ) * t)) -
        Real.exp (-(m : ℝ) * t) * (Real.exp (-(m : ℝ) * t) * -(m : ℝ))) /
        (1 + Real.exp (-(m : ℝ) * t)) ^ 2)) =
      (m : ℝ) ^ 3 * (tau3 m : ℝ) *
        (Real.exp (-(m : ℝ) * t) / (1 + Real.exp (-(m : ℝ) * t)) ^ 2) := by ring
  have hfn : (fun x => -((m : ℝ) ^ 2 * (tau3 m : ℝ) *
        (Real.exp (-(m : ℝ) * x) / (1 + Real.exp (-(m : ℝ) * x))))) =
      -(fun x => (m : ℝ) ^ 2 * (tau3 m : ℝ) *
        (Real.exp (-(m : ℝ) * x) / (1 + Real.exp (-(m : ℝ) * x)))) := rfl
  rw [hval] at hmul
  exact hmul

lemma chebyshev_R_poly (K n : ℕ) (t : ℝ) (hSK : S_cap K ≤ n) (hSKpos : 1 ≤ S_cap K)
    (hmu : mu_fin K n t = (n : ℝ) - (S_cap K : ℝ) / 2) :
    (1 - 4 * var_fin K n t / (S_cap K : ℝ) ^ 2) * Real.exp (F_fin K n t) ≤
      ∑ j ∈ Finset.Icc (n - S_cap K) n,
        ((R_poly K n).coeff j : ℝ) * Real.exp (-(j : ℝ) * t) := by
  set D := max (R_poly K n).natDegree n
  have hD : (R_poly K n).natDegree < D + 1 := Nat.lt_succ_of_le (le_max_left _ _)
  let g : ℝ → ℝ := fun x =>
    ∑ j ∈ Finset.range (D + 1), ((R_poly K n).coeff j : ℝ) * Real.exp (-(j : ℝ) * x)
  let g1 : ℝ → ℝ := fun x =>
    ∑ j ∈ Finset.range (D + 1), -(j : ℝ) * ((R_poly K n).coeff j : ℝ) * Real.exp (-(j : ℝ) * x)
  let g2 : ℝ → ℝ := fun x =>
    ∑ j ∈ Finset.range (D + 1), (j : ℝ) ^ 2 * ((R_poly K n).coeff j : ℝ) * Real.exp (-(j : ℝ) * x)
  have hg_eq : ∀ x, g x = Real.exp (F_fin K n x) := by
    intro x
    have hprod := eval_prod_poly (Finset.Icc (K + 1) n) D hD x
    change g x = ∏ m ∈ Finset.Icc (K + 1) n, (1 + Real.exp (-(m : ℝ) * x)) ^ (m * tau3 m) at hprod
    rw [hprod]
    unfold F_fin
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun m _ => ?_
    have hpos : 0 < 1 + Real.exp (-(m : ℝ) * x) := by linarith [Real.exp_pos (-(m : ℝ) * x)]
    rw [show (m : ℝ) * (tau3 m : ℝ) * Real.log (1 + Real.exp (-(m : ℝ) * x)) =
        ((m * tau3 m : ℕ) : ℝ) * Real.log (1 + Real.exp (-(m : ℝ) * x)) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hpos]
  have hg_pos : ∀ x, 0 < g x := fun x => by rw [hg_eq x]; exact Real.exp_pos _
  have hdg : ∀ x, HasDerivAt g (g1 x) x := by
    intro x
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hexp : HasDerivAt (fun y => Real.exp (-(j : ℝ) * y))
        (Real.exp (-(j : ℝ) * x) * (-(j : ℝ))) x := by
      have := ((hasDerivAt_id x).const_mul (-(j : ℝ))).exp
      simpa [mul_comm] using this
    have hmul := hexp.const_mul ((R_poly K n).coeff j : ℝ)
    have hval : ((R_poly K n).coeff j : ℝ) * (Real.exp (-(j : ℝ) * x) * -(j : ℝ)) =
        -(j : ℝ) * ((R_poly K n).coeff j : ℝ) * Real.exp (-(j : ℝ) * x) := by ring
    rwa [hval] at hmul
  have hdg1 : ∀ x, HasDerivAt g1 (g2 x) x := by
    intro x
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hexp : HasDerivAt (fun y => Real.exp (-(j : ℝ) * y))
        (Real.exp (-(j : ℝ) * x) * (-(j : ℝ))) x := by
      have := ((hasDerivAt_id x).const_mul (-(j : ℝ))).exp
      simpa [mul_comm] using this
    have hmul := hexp.const_mul (-(j : ℝ) * ((R_poly K n).coeff j : ℝ))
    have hval : (-(j : ℝ) * ((R_poly K n).coeff j : ℝ)) * (Real.exp (-(j : ℝ) * x) * -(j : ℝ)) =
        (j : ℝ) ^ 2 * ((R_poly K n).coeff j : ℝ) * Real.exp (-(j : ℝ) * x) := by ring
    have hfn : (fun y => -(j : ℝ) * ((R_poly K n).coeff j : ℝ) * Real.exp (-(j : ℝ) * y)) =
        fun y => (-(j : ℝ) * ((R_poly K n).coeff j : ℝ)) * Real.exp (-(j : ℝ) * y) := rfl
    rwa [hval] at hmul
  have hlog_eq : (fun x => Real.log (g x)) = F_fin K n := by
    funext x; rw [hg_eq x, Real.log_exp]
  have hmu_eq : ∀ x, g1 x / g x = -mu_fin K n x := by
    intro x
    have h1 : HasDerivAt (fun y => Real.log (g y)) (g1 x / g x) x := (hdg x).log (hg_pos x).ne'
    have h2 : HasDerivAt (fun y => Real.log (g y)) (-mu_fin K n x) x := by
      rw [hlog_eq]; exact hasDerivAt_F_fin K n x
    exact h1.unique h2
  have hvar_eq : (g2 t * g t - (g1 t) ^ 2) / (g t) ^ 2 = var_fin K n t := by
    have h1 : HasDerivAt (fun y => g1 y / g y) ((g2 t * g t - g1 t * g1 t) / (g t) ^ 2) t :=
      (hdg1 t).div (hdg t) (hg_pos t).ne'
    have h2 : HasDerivAt (fun y => g1 y / g y) (var_fin K n t) t := by
      have hfn : (fun y => g1 y / g y) = fun y => -mu_fin K n y := funext hmu_eq
      rw [hfn]; exact hasDerivAt_neg_mu_fin K n t
    have heq := h1.unique h2
    rw [← sq] at heq
    exact heq
  set μ := mu_fin K n t
  have hsq_sum : ∑ j ∈ Finset.range (D + 1),
      ((j : ℝ) - μ) ^ 2 * (((R_poly K n).coeff j : ℝ) * Real.exp (-(j : ℝ) * t)) =
      var_fin K n t * g t := by
    have hexpand : ∑ j ∈ Finset.range (D + 1),
        ((j : ℝ) - μ) ^ 2 * (((R_poly K n).coeff j : ℝ) * Real.exp (-(j : ℝ) * t)) =
        g2 t + 2 * μ * g1 t + μ ^ 2 * g t := by
      simp only [g, g1, g2, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hexpand]
    have hg1_val : g1 t = -μ * g t := by
      have := hmu_eq t
      rw [div_eq_iff (hg_pos t).ne'] at this
      exact this
    have hg2_val : g2 t = var_fin K n t * g t + μ ^ 2 * g t := by
      rw [← hvar_eq, hg1_val]
      field_simp [(hg_pos t).ne']
      ring
    rw [hg2_val, hg1_val]
    ring
  have hsub : Finset.Icc (n - S_cap K) n ⊆ Finset.range (D + 1) := by
    intro j hj
    simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
    have hnD : n ≤ D := le_max_right _ _
    omega
  set I := Finset.Icc (n - S_cap K) n
  have hsplit : g t = (∑ j ∈ I, ((R_poly K n).coeff j : ℝ) * Real.exp (-(j : ℝ) * t)) +
      (∑ j ∈ Finset.range (D + 1) \ I, ((R_poly K n).coeff j : ℝ) * Real.exp (-(j : ℝ) * t)) := by
    have hs := Finset.sum_sdiff hsub (f := fun j => ((R_poly K n).coeff j : ℝ) * Real.exp (-(j : ℝ) * t))
    dsimp [g]; linarith
  have htail_bd : ((S_cap K : ℝ) ^ 2 / 4) *
      (∑ j ∈ Finset.range (D + 1) \ I, ((R_poly K n).coeff j : ℝ) * Real.exp (-(j : ℝ) * t)) ≤
      var_fin K n t * g t := by
    rw [Finset.mul_sum, ← hsq_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_subset : Finset.range (D + 1) \ I ⊆ Finset.range (D + 1))
      (fun j _ _ => by positivity))
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_not : j ∉ I := (Finset.mem_sdiff.mp hj).2
    have hdist : (S_cap K : ℝ) / 2 ≤ |(j : ℝ) - μ| := by
      simp only [I, Finset.mem_Icc, not_and_or, not_le] at hj_not
      have hS0 : (0 : ℝ) ≤ (S_cap K : ℝ) := by positivity
      rw [hmu]
      rcases hj_not with hlt | hgt
      · have hle : (j : ℝ) ≤ (n : ℝ) - (S_cap K : ℝ) := by
          have : j + S_cap K ≤ n := by omega
          have hcast : (j : ℝ) + (S_cap K : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hge : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hgt.le
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hsq : (S_cap K : ℝ) ^ 2 / 4 ≤ ((j : ℝ) - μ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hdist 2
      rw [sq_abs] at this
      linarith [show ((S_cap K : ℝ) / 2) ^ 2 = (S_cap K : ℝ) ^ 2 / 4 by ring]
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  have hSpos : (0 : ℝ) < (S_cap K : ℝ) := by positivity
  have htail_div : ∑ j ∈ Finset.range (D + 1) \ I, ((R_poly K n).coeff j : ℝ) * Real.exp (-(j : ℝ) * t) ≤
      (4 * var_fin K n t / (S_cap K : ℝ) ^ 2) * g t := by
    have h1 : (S_cap K : ℝ) ^ 2 / 4 > 0 := by positivity
    rw [show (4 * var_fin K n t / (S_cap K : ℝ) ^ 2) * g t =
        (var_fin K n t * g t) / ((S_cap K : ℝ) ^ 2 / 4) by field_simp [hSpos.ne']]
    rw [le_div_iff₀ h1, mul_comm]
    exact htail_bd
  rw [← hg_eq t]
  linarith

lemma log_a_upper (n : ℕ) (t : ℝ) (ht : 0 < t) :
    Real.log (a n : ℝ) ≤ (n : ℝ) * t + F_inf t := by
  set P := ∏ m ∈ Finset.Icc 1 n, (1 + (Polynomial.X : Polynomial ℕ) ^ m) ^ (m * tau3 m)
  set D := max P.natDegree n
  have hD : P.natDegree < D + 1 := Nat.lt_succ_of_le (le_max_left _ _)
  have hn_mem : n ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))
  have hsingle : (a n : ℝ) * Real.exp (-(n : ℝ) * t) ≤
      ∑ j ∈ Finset.range (D + 1), (P.coeff j : ℝ) * Real.exp (-(j : ℝ) * t) :=
    Finset.single_le_sum (f := fun j => (P.coeff j : ℝ) * Real.exp (-(j : ℝ) * t))
      (fun _ _ => by positivity) hn_mem
  have heval := eval_prod_poly (Finset.Icc 1 n) D hD t
  change ∑ j ∈ Finset.range (D + 1), (P.coeff j : ℝ) * Real.exp (-(j : ℝ) * t) =
    ∏ m ∈ Finset.Icc 1 n, (1 + Real.exp (-(m : ℝ) * t)) ^ (m * tau3 m) at heval
  have hprod_eq : ∏ m ∈ Finset.Icc 1 n, (1 + Real.exp (-(m : ℝ) * t)) ^ (m * tau3 m) =
      Real.exp (∑ m ∈ Finset.Icc 1 n, (m : ℝ) * (tau3 m : ℝ) * Real.log (1 + Real.exp (-t * (m : ℝ)))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun m _ => ?_
    have hpos : 0 < 1 + Real.exp (-t * (m : ℝ)) := by linarith [Real.exp_pos (-t * (m : ℝ))]
    rw [show -(m : ℝ) * t = -t * (m : ℝ) by ring,
      show (m : ℝ) * (tau3 m : ℝ) * Real.log (1 + Real.exp (-t * (m : ℝ))) =
        ((m * tau3 m : ℕ) : ℝ) * Real.log (1 + Real.exp (-t * (m : ℝ))) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hpos]
  have hsum_le : ∑ m ∈ Finset.Icc 1 n, (m : ℝ) * (tau3 m : ℝ) * Real.log (1 + Real.exp (-t * (m : ℝ))) ≤
      F_inf t :=
    (F_inf_summable t ht).sum_le_tsum (Finset.Icc 1 n) fun m _ =>
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Real.exp_pos (-t * (m : ℝ))]))
  have hapos : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast a_pos n
  have hineq : (a n : ℝ) * Real.exp (-(n : ℝ) * t) ≤ Real.exp (F_inf t) :=
    le_trans hsingle (by rw [heval, hprod_eq]; exact Real.exp_le_exp.mpr hsum_le)
  have hlog := Real.log_le_log (by positivity) hineq
  rw [Real.log_mul hapos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
  linarith

lemma log_a_lower (K n : ℕ) (t : ℝ) (ht : 0 < t) (hKn : K ≤ n)
    (hSK : S_cap K ≤ n) (hSKpos : 1 ≤ S_cap K)
    (hmu : mu_fin K n t = (n : ℝ) - (S_cap K : ℝ) / 2)
    (hvar : 4 * var_fin K n t / (S_cap K : ℝ) ^ 2 ≤ 1 / 2) :
    (n : ℝ) * t + F_fin K n t - (S_cap K : ℝ) * t - Real.log 2 ≤ Real.log (a n : ℝ) := by
  have ha_conv : (∑ j ∈ Finset.Icc (n - S_cap K) n, ((R_poly K n).coeff j : ℝ)) ≤ (a n : ℝ) := by
    have hnat : ∑ j ∈ Finset.Icc (n - S_cap K) n, (R_poly K n).coeff j ≤ a n := by
      change ∑ j ∈ Finset.Icc (n - S_cap K) n, (R_poly K n).coeff j ≤
        (∏ m ∈ Finset.Icc 1 n, (1 + (Polynomial.X : Polynomial ℕ) ^ m) ^ (m * tau3 m)).coeff n
      rw [← Q_mul_R_eq K n hKn, mul_comm, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hsub : Finset.Icc (n - S_cap K) n ⊆ Finset.range (n + 1) := by
        intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
      refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : n - S_cap K ≤ j := (Finset.mem_Icc.mp hj).1
      have hnj : n - j ≤ S_cap K := by omega
      have hQ1 : 1 ≤ (Q_poly K).coeff (n - j) := greedy_Q_poly K (n - j) hnj
      have hmul := Nat.mul_le_mul_left ((R_poly K n).coeff j) hQ1
      simpa using hmul
    exact_mod_cast hnat
  have hweighted : Real.exp (-(S_cap K : ℝ) * t) *
      (∑ j ∈ Finset.Icc (n - S_cap K) n, ((R_poly K n).coeff j : ℝ) * Real.exp (-(j : ℝ) * t)) ≤
      (a n : ℝ) * Real.exp (-(n : ℝ) * t) := by
    calc Real.exp (-(S_cap K : ℝ) * t) *
          (∑ j ∈ Finset.Icc (n - S_cap K) n, ((R_poly K n).coeff j : ℝ) * Real.exp (-(j : ℝ) * t))
        = ∑ j ∈ Finset.Icc (n - S_cap K) n,
            ((R_poly K n).coeff j : ℝ) * Real.exp (-(S_cap K : ℝ) * t + -(j : ℝ) * t) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.exp_add]; ring
      _ ≤ ∑ j ∈ Finset.Icc (n - S_cap K) n,
            ((R_poly K n).coeff j : ℝ) * Real.exp (-(n : ℝ) * t) := by
          refine Finset.sum_le_sum fun j hj => ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hj1 : n - S_cap K ≤ j := (Finset.mem_Icc.mp hj).1
          have hle : (n : ℝ) ≤ (S_cap K : ℝ) + (j : ℝ) := by
            have : n ≤ S_cap K + j := by omega
            exact_mod_cast this
          nlinarith
      _ = (∑ j ∈ Finset.Icc (n - S_cap K) n, ((R_poly K n).coeff j : ℝ)) * Real.exp (-(n : ℝ) * t) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (a n : ℝ) * Real.exp (-(n : ℝ) * t) :=
          mul_le_mul_of_nonneg_right ha_conv (Real.exp_pos _).le
  have hcheb := chebyshev_R_poly K n t hSK hSKpos hmu
  have hhalf : (1 / 2 : ℝ) * Real.exp (F_fin K n t) ≤
      (1 - 4 * var_fin K n t / (S_cap K : ℝ) ^ 2) * Real.exp (F_fin K n t) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hcomb : Real.exp (-(S_cap K : ℝ) * t) * ((1 / 2 : ℝ) * Real.exp (F_fin K n t)) ≤
      (a n : ℝ) * Real.exp (-(n : ℝ) * t) :=
    le_trans (mul_le_mul_of_nonneg_left (le_trans hhalf hcheb) (Real.exp_pos _).le) hweighted
  have hapos : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast a_pos n
  have hlog := Real.log_le_log (by positivity) hcomb
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_mul (by norm_num : (1 / 2 : ℝ) ≠ 0) (Real.exp_pos _).ne',
    Real.log_mul hapos.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_exp, Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_one] at hlog
  linarith

/-! ### Part 9: Optimal `t_opt`, IVT, and final `IsEquivalent` theorem -/

noncomputable def target (n : ℕ) : ℝ :=
  (3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) *
    (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3)

noncomputable def t_opt (n : ℕ) : ℝ :=
  (zeta3 / 12) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3)

lemma target_pos (n : ℕ) (hn : 2 ≤ n) : 0 < target n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hz := zeta3_pos
  unfold target
  positivity

lemma t_opt_pos (n : ℕ) (hn : 2 ≤ n) : 0 < t_opt n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hz := zeta3_pos
  unfold t_opt
  positivity

lemma rpow_12_third :
    (12 : ℝ) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [show (12 : ℝ) = (2 : ℝ) ^ (2 : ℝ) * (3 : ℝ) by norm_num,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
  norm_num

lemma n_mul_t_opt (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) * t_opt n = (2 / 3 : ℝ) * target n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hz := zeta3_pos
  unfold t_opt target
  rw [Real.div_rpow hz.le (by norm_num : (0 : ℝ) ≤ 12), rpow_12_third]
  have hn_pow : (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [div_eq_iff (Real.rpow_pos_of_pos hn0 _).ne', ← Real.rpow_add hn0]
    norm_num
  have h2_pow : (2 : ℝ) ^ ((5 : ℝ) / 3) = 2 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [show (5 : ℝ) / 3 = 1 + 2 / 3 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_one]
  have h3_pow : (3 : ℝ) = (3 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    norm_num
  calc (n : ℝ) * (zeta3 ^ ((1 : ℝ) / 3) / ((2 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3)) *
          (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3))
      = zeta3 ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) *
          ((n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3)) / ((2 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3)) := by ring
    _ = zeta3 ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) /
          ((2 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3)) := by rw [hn_pow]
    _ = 2 / 3 * ((3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) *
          (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3)) := by
        rw [h2_pow]
        have h2p : (0 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
        have h3p : (0 : ℝ) < (3 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
        field_simp [h2p.ne', h3p.ne']
        rw [mul_assoc (Real.log (n : ℝ) ^ ((2 : ℝ) / 3)), ← h3_pow, mul_comm]

lemma t_opt_cube (n : ℕ) (hn : 2 ≤ n) :
    (t_opt n) ^ 3 = (zeta3 / 12) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hz := zeta3_pos
  unfold t_opt
  rw [div_pow, mul_pow, ← Real.rpow_natCast ((zeta3 / 12) ^ _), ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast ((Real.log _) ^ _), ← Real.rpow_mul hlog0.le,
    ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn0.le]
  norm_num

lemma mu_term_t_opt (n : ℕ) (hn : 2 ≤ n) :
    (3 / 4 : ℝ) * zeta3 * ((1 / 3 : ℝ) * Real.log (n : ℝ)) ^ 2 / (t_opt n) ^ 3 = (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hz := zeta3_pos
  rw [t_opt_cube n hn]
  field_simp [hn0.ne', hlog0.ne', hz.ne']
  ring

lemma F_term_t_opt (n : ℕ) (hn : 2 ≤ n) :
    (3 / 8 : ℝ) * zeta3 * ((1 / 3 : ℝ) * Real.log (n : ℝ)) ^ 2 / (t_opt n) ^ 2 =
      (1 / 3 : ℝ) * target n := by
  have ht0 := t_opt_pos n hn
  have hmu := mu_term_t_opt n hn
  have hnt := n_mul_t_opt n hn
  have h1 : (3 / 8 : ℝ) * zeta3 * ((1 / 3 : ℝ) * Real.log (n : ℝ)) ^ 2 / (t_opt n) ^ 2 =
      (1 / 2 : ℝ) * ((3 / 4 : ℝ) * zeta3 * ((1 / 3 : ℝ) * Real.log (n : ℝ)) ^ 2 / (t_opt n) ^ 3) * t_opt n := by
    field_simp [ht0.ne']; ring
  rw [h1, hmu]
  linarith

lemma tendsto_log_div_rpow (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ r) atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  exact h.comp tendsto_natCast_atTop_atTop

lemma tendsto_t_opt_zero : Tendsto t_opt atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 2)) atTop (nhds 0) :=
      tendsto_log_div_rpow (1 / 2) (by norm_num)
    have h2 : Tendsto (fun n : ℕ => (Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 2)) ^ ((2 : ℝ) / 3))
        atTop (nhds ((0 : ℝ) ^ ((2 : ℝ) / 3))) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 3)).continuousAt.tendsto.comp h1
    rw [Real.zero_rpow (by norm_num)] at h2
    have h3 := h2.const_mul ((zeta3 / 12) ^ ((1 : ℝ) / 3))
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    unfold t_opt
    rw [Real.div_rpow hlog0 (by positivity), ← Real.rpow_mul hn0.le]
    norm_num
    ring
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact t_opt_pos n hn

lemma tendsto_log_inv_c_t_opt (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log (1 / (c * t_opt n)) / Real.log (n : ℝ))
      atTop (nhds (1 / 3 : ℝ)) := by
  have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have h' : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa [Real.rpow_one] using h
    exact h'.comp hlogn
  have hconst : Tendsto (fun n : ℕ => Real.log (c * (zeta3 / 12) ^ ((1 : ℝ) / 3)) / Real.log (n : ℝ))
      atTop (nhds 0) := tendsto_const_nhds.div_atTop hlogn
  have hlim : Tendsto (fun n : ℕ => (1 / 3 : ℝ) - (2 / 3 : ℝ) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) -
      Real.log (c * (zeta3 / 12) ^ ((1 : ℝ) / 3)) / Real.log (n : ℝ)) atTop (nhds (1 / 3 : ℝ)) := by
    have := ((tendsto_const_nhds (x := (1 / 3 : ℝ))).sub (hloglog.const_mul (2 / 3 : ℝ))).sub hconst
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hz := zeta3_pos
  have hC0 : 0 < c * (zeta3 / 12) ^ ((1 : ℝ) / 3) := by positivity
  have hrew : 1 / (c * t_opt n) =
      (n : ℝ) ^ ((1 : ℝ) / 3) / (c * (zeta3 / 12) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)) := by
    unfold t_opt
    field_simp [hc.ne', (Real.rpow_pos_of_pos hn0 _).ne', (Real.rpow_pos_of_pos hlog0 _).ne']
  rw [hrew, Real.log_div (by positivity) (by positivity),
    Real.log_mul hC0.ne' (by positivity),
    Real.log_rpow hn0, Real.log_rpow hlog0]
  field_simp [hlog0.ne']
  ring

lemma tendsto_F_inf_c_t_opt (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => F_inf (c * t_opt n) / target n) atTop (nhds (1 / (3 * c ^ 2))) := by
  have ht_zero : Tendsto (fun n : ℕ => c * t_opt n) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (tendsto_nhdsWithin_iff.mp tendsto_t_opt_zero).1.const_mul c
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact mul_pos hc (t_opt_pos n hn)
  have h1 := tendsto_F_inf.comp ht_zero
  have h2 := (tendsto_log_inv_c_t_opt c hc).pow 2
  have hprod := (h1.mul h2).const_mul (8 / (zeta3 * c ^ 2))
  have hlim : 8 / (zeta3 * c ^ 2) * ((3 / 8 : ℝ) * zeta3 * ((1 / 3 : ℝ) ^ 2)) =
      1 / (3 * c ^ 2) := by
    field_simp [zeta3_pos.ne', hc.ne']
  rw [hlim] at hprod
  have hsmall : ∀ᶠ n : ℕ in atTop, c * t_opt n < 1 / 2 :=
    (tendsto_nhdsWithin_iff.mp ht_zero).1.eventually (Iio_mem_nhds (by norm_num))
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hsmall] with n hn hlt
  have hlog0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have ht0 := t_opt_pos n hn
  have hT0 := target_pos n hn
  have hFt := F_term_t_opt n hn
  have hLpos : 0 < Real.log (1 / (c * t_opt n)) :=
    Real.log_pos (by rw [one_lt_div (mul_pos hc ht0)]; linarith)
  have htarget_eq : target n =
      3 * ((3 / 8 : ℝ) * zeta3 * ((1 / 3 : ℝ) * Real.log (n : ℝ)) ^ 2 / (t_opt n) ^ 2) := by
    linarith
  dsimp only [Function.comp_apply]
  rw [htarget_eq]
  field_simp [zeta3_pos.ne', hc.ne', ht0.ne', hlog0.ne', hLpos.ne']

lemma tendsto_mu_inf_c_t_opt (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => mu_inf (c * t_opt n) / (n : ℝ)) atTop (nhds (1 / c ^ 3)) := by
  have ht_zero : Tendsto (fun n : ℕ => c * t_opt n) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (tendsto_nhdsWithin_iff.mp tendsto_t_opt_zero).1.const_mul c
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact mul_pos hc (t_opt_pos n hn)
  have h1 := tendsto_mu_inf.comp ht_zero
  have h2 := (tendsto_log_inv_c_t_opt c hc).pow 2
  have hprod := (h1.mul h2).const_mul (12 / (zeta3 * c ^ 3))
  have hlim : 12 / (zeta3 * c ^ 3) * ((3 / 4 : ℝ) * zeta3 * ((1 / 3 : ℝ) ^ 2)) =
      1 / c ^ 3 := by
    field_simp [zeta3_pos.ne', hc.ne']; ring
  rw [hlim] at hprod
  have hsmall : ∀ᶠ n : ℕ in atTop, c * t_opt n < 1 / 2 :=
    (tendsto_nhdsWithin_iff.mp ht_zero).1.eventually (Iio_mem_nhds (by norm_num))
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hsmall] with n hn hlt
  have hlog0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have ht0 := t_opt_pos n hn
  have hmt := mu_term_t_opt n hn
  have hLpos : 0 < Real.log (1 / (c * t_opt n)) :=
    Real.log_pos (by rw [one_lt_div (mul_pos hc ht0)]; linarith)
  dsimp only [Function.comp_apply]
  conv_rhs => rw [← hmt]
  field_simp [zeta3_pos.ne', hc.ne', ht0.ne', hlog0.ne', hLpos.ne']
  ring

lemma exp_neg_le_div_pow4 (x : ℝ) (hx : 0 < x) :
    Real.exp (-x) ≤ 256 / x ^ 4 := by
  have h1 : x / 4 ≤ Real.exp (x / 4) := by linarith [Real.add_one_le_exp (x / 4)]
  have h4 : (x / 4) ^ 4 ≤ Real.exp x := by
    have := pow_le_pow_left₀ (by positivity) h1 4
    rw [← Real.exp_nat_mul] at this
    rw [show ((4 : ℕ) : ℝ) * (x / 4) = x by push_cast; ring] at this
    exact this
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hx 4)]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  rw [inv_mul_le_iff₀ hexp_pos]
  linarith [show (x / 4) ^ 4 = x ^ 4 / 256 by ring]

lemma tsum_sub_Icc_le {f g : ℕ → ℝ} (hf0 : f 0 = 0) (hfsum : Summable f)
    (hgsum : Summable g) (hgnn : ∀ m, 0 ≤ g m) (n : ℕ) (hle : ∀ m, n + 1 ≤ m → f m ≤ g m) :
    (∑' m : ℕ, f m) - (∑ m ∈ Finset.Icc 1 n, f m) ≤ ∑' m : ℕ, g m := by
  have htend : Tendsto (fun N : ℕ => (∑ m ∈ Finset.Icc 1 N, f m) - (∑ m ∈ Finset.Icc 1 n, f m))
      atTop (nhds ((∑' m : ℕ, f m) - (∑ m ∈ Finset.Icc 1 n, f m))) := by
    have h1 := hfsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have h2 : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N, f m =
        ∑ m ∈ Finset.range (N + 1), f m := by
      intro N
      rw [Finset.sum_range_succ', hf0, add_zero]
      symm
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro b hb; simp only [Finset.mem_Icc] at hb
        exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    simp_rw [h2]
    exact h1.sub_const _
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop n] with N hNn
  have hsplit : ∑ m ∈ Finset.Icc 1 N, f m =
      (∑ m ∈ Finset.Icc 1 n, f m) + (∑ m ∈ Finset.Icc (n + 1) N, f m) := by
    rw [← Finset.sum_union]
    · congr 1; ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    · rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [Finset.mem_Icc] at hm1 hm2; omega
  rw [hsplit, add_sub_cancel_left]
  calc ∑ m ∈ Finset.Icc (n + 1) N, f m
      ≤ ∑ m ∈ Finset.Icc (n + 1) N, g m :=
        Finset.sum_le_sum fun m hm => hle m (Finset.mem_Icc.mp hm).1
    _ ≤ ∑' m : ℕ, g m := hgsum.sum_le_tsum _ (fun m _ => hgnn m)

lemma F_inf_sub_F_fin_le (K n : ℕ) (t : ℝ) (ht : 0 < t) (hKn : K ≤ n) :
    F_inf t - F_fin K n t ≤
      Real.log 2 * (∑ m ∈ Finset.Icc 1 K, (m : ℝ) * (tau3 m : ℝ)) +
        Real.exp (-(n : ℝ) * t / 2) * S3 (t / 2) := by
  let f : ℕ → ℝ := fun m => (m : ℝ) * (tau3 m : ℝ) * Real.log (1 + Real.exp (-t * (m : ℝ)))
  let g : ℕ → ℝ := fun m => Real.exp (-(n : ℝ) * t / 2) *
    ((m : ℝ) * (tau3 m : ℝ) * Real.exp (-(t / 2) * (m : ℝ)))
  have htail : F_inf t - ∑ m ∈ Finset.Icc 1 n, f m ≤ Real.exp (-(n : ℝ) * t / 2) * S3 (t / 2) := by
    have h := tsum_sub_Icc_le (f := f) (g := g) (by simp [f]) (F_inf_summable t ht)
      ((S3_summable (t / 2) (by linarith)).mul_left _) (fun m => by dsimp [g]; positivity) n ?_
    · rw [show (∑' m : ℕ, g m) = Real.exp (-(n : ℝ) * t / 2) * S3 (t / 2) by
        dsimp [g, S3]; rw [tsum_mul_left]] at h
      exact h
    · intro m hm
      dsimp [f, g]
      have hlog : Real.log (1 + Real.exp (-t * (m : ℝ))) ≤ Real.exp (-t * (m : ℝ)) := by
        have := Real.log_le_sub_one_of_pos (by linarith [Real.exp_pos (-t * (m : ℝ))] :
          0 < 1 + Real.exp (-t * (m : ℝ)))
        linarith
      have hexp : Real.exp (-t * (m : ℝ)) ≤ Real.exp (-(n : ℝ) * t / 2) * Real.exp (-(t / 2) * (m : ℝ)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : n ≤ m)
        nlinarith
      have h1 := mul_le_mul_of_nonneg_left (le_trans hlog hexp) (by positivity : 0 ≤ (m : ℝ) * (tau3 m : ℝ))
      linarith [show (m : ℝ) * (tau3 m : ℝ) * (Real.exp (-(n : ℝ) * t / 2) * Real.exp (-(t / 2) * (m : ℝ))) =
        Real.exp (-(n : ℝ) * t / 2) * ((m : ℝ) * (tau3 m : ℝ) * Real.exp (-(t / 2) * (m : ℝ))) by ring]
  have hsplit : ∑ m ∈ Finset.Icc 1 n, f m = (∑ m ∈ Finset.Icc 1 K, f m) + F_fin K n t := by
    have hrew : F_fin K n t = ∑ m ∈ Finset.Icc (K + 1) n, f m := by
      unfold F_fin; refine Finset.sum_congr rfl fun m _ => by dsimp [f]; ring_nf
    rw [hrew, ← Finset.sum_union]
    · congr 1; ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    · rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [Finset.mem_Icc] at hm1 hm2; omega
  have hhead : ∑ m ∈ Finset.Icc 1 K, f m ≤ Real.log 2 * ∑ m ∈ Finset.Icc 1 K, (m : ℝ) * (tau3 m : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    dsimp [f]
    have hexp1 : Real.exp (-t * (m : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hlog2 : Real.log (1 + Real.exp (-t * (m : ℝ))) ≤ Real.log 2 :=
      Real.log_le_log (by linarith [Real.exp_pos (-t * (m : ℝ))]) (by linarith)
    have := mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ (m : ℝ) * (tau3 m : ℝ))
    linarith
  linarith

lemma mu_inf_sub_mu_fin_le (K n : ℕ) (t : ℝ) (ht : 0 < t) (hKn : K ≤ n) :
    mu_inf t - mu_fin K n t ≤
      (S_cap K : ℝ) + Real.exp (-(n : ℝ) * t / 2) * T3 (t / 2) := by
  let f : ℕ → ℝ := fun m => (m : ℝ) ^ 2 * (tau3 m : ℝ) *
    (Real.exp (-t * (m : ℝ)) / (1 + Real.exp (-t * (m : ℝ))))
  let g : ℕ → ℝ := fun m => Real.exp (-(n : ℝ) * t / 2) *
    ((m : ℝ) ^ 2 * (tau3 m : ℝ) * Real.exp (-(t / 2) * (m : ℝ)))
  have htail : mu_inf t - ∑ m ∈ Finset.Icc 1 n, f m ≤ Real.exp (-(n : ℝ) * t / 2) * T3 (t / 2) := by
    have h := tsum_sub_Icc_le (f := f) (g := g) (by simp [f]) (mu_inf_summable t ht)
      ((T3_summable (t / 2) (by linarith)).mul_left _) (fun m => by dsimp [g]; positivity) n ?_
    · rw [show (∑' m : ℕ, g m) = Real.exp (-(n : ℝ) * t / 2) * T3 (t / 2) by
        dsimp [g, T3]; rw [tsum_mul_left]] at h
      exact h
    · intro m hm
      dsimp [f, g]
      have hdiv : Real.exp (-t * (m : ℝ)) / (1 + Real.exp (-t * (m : ℝ))) ≤ Real.exp (-t * (m : ℝ)) :=
        div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-t * (m : ℝ))])
      have hexp : Real.exp (-t * (m : ℝ)) ≤ Real.exp (-(n : ℝ) * t / 2) * Real.exp (-(t / 2) * (m : ℝ)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : n ≤ m)
        nlinarith
      have h1 := mul_le_mul_of_nonneg_left (le_trans hdiv hexp) (by positivity : 0 ≤ (m : ℝ) ^ 2 * (tau3 m : ℝ))
      linarith [show (m : ℝ) ^ 2 * (tau3 m : ℝ) * (Real.exp (-(n : ℝ) * t / 2) * Real.exp (-(t / 2) * (m : ℝ))) =
        Real.exp (-(n : ℝ) * t / 2) * ((m : ℝ) ^ 2 * (tau3 m : ℝ) * Real.exp (-(t / 2) * (m : ℝ))) by ring]
  have hsplit : ∑ m ∈ Finset.Icc 1 n, f m = (∑ m ∈ Finset.Icc 1 K, f m) + mu_fin K n t := by
    have hrew : mu_fin K n t = ∑ m ∈ Finset.Icc (K + 1) n, f m := by
      unfold mu_fin; refine Finset.sum_congr rfl fun m _ => by dsimp [f]; ring_nf
    rw [hrew, ← Finset.sum_union]
    · congr 1; ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    · rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [Finset.mem_Icc] at hm1 hm2; omega
  have hhead : ∑ m ∈ Finset.Icc 1 K, f m ≤ (S_cap K : ℝ) := by
    simp only [S_cap, Nat.cast_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    dsimp [f]
    push_cast
    have hle1 : Real.exp (-t * (m : ℝ)) / (1 + Real.exp (-t * (m : ℝ))) ≤ 1 := by
      rw [div_le_one (by linarith [Real.exp_pos (-t * (m : ℝ))])]
      linarith
    have := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ (m : ℝ) ^ 2 * (tau3 m : ℝ))
    linarith
  linarith

lemma mu_fin_le_mu_inf (K n : ℕ) (t : ℝ) (ht : 0 < t) :
    mu_fin K n t ≤ mu_inf t := by
  have hsum := mu_inf_summable t ht
  have hrew : mu_fin K n t = ∑ m ∈ Finset.Icc (K + 1) n,
      (m : ℝ) ^ 2 * (tau3 m : ℝ) * (Real.exp (-t * (m : ℝ)) / (1 + Real.exp (-t * (m : ℝ)))) := by
    unfold mu_fin; refine Finset.sum_congr rfl fun m _ => by ring_nf
  rw [hrew]
  exact hsum.sum_le_tsum _ (fun _ _ => by positivity)

lemma F_inf_antitone {t1 t2 : ℝ} (ht1 : 0 < t1) (hle : t1 ≤ t2) :
    F_inf t2 ≤ F_inf t1 := by
  refine Summable.tsum_le_tsum (fun m => ?_) (F_inf_summable t2 (lt_of_lt_of_le ht1 hle))
    (F_inf_summable t1 ht1)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.log_le_log (by linarith [Real.exp_pos (-t2 * m)]) ?_
  linarith [Real.exp_le_exp.mpr (by nlinarith : -t2 * (m : ℝ) ≤ -t1 * (m : ℝ))]

lemma var_fin_le_U3 (K n : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    var_fin K n t ≤ U3 t := by
  have hsum := (U3_summable_and_upper t ht0 ht1).1
  refine le_trans ?_ (hsum.sum_le_tsum (Finset.Icc (K + 1) n) (fun _ _ => by positivity))
  refine Finset.sum_le_sum fun m _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show -(m : ℝ) * t = -t * (m : ℝ) by ring]
  exact div_le_self (Real.exp_pos _).le (by nlinarith [Real.exp_pos (-t * (m : ℝ))])

lemma upper_bound_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log (a n : ℝ) ≤ (1 + ε) * target n := by
  have hF := (tendsto_F_inf_c_t_opt 1 zero_lt_one).eventually
    (Iio_mem_nhds (by norm_num; linarith : (1 : ℝ) / (3 * 1 ^ 2) < 1 / 3 + ε))
  filter_upwards [eventually_ge_atTop 2, hF] with n hn hFlt
  have hT0 := target_pos n hn
  have hup := log_a_upper n (t_opt n) (t_opt_pos n hn)
  have hnt := n_mul_t_opt n hn
  have hFbd : F_inf (t_opt n) ≤ (1 / 3 + ε) * target n := by
    rw [one_mul] at hFlt
    exact (div_le_iff₀ hT0).mp hFlt.le
  linarith

lemma S3_le_T3 (a : ℝ) (ha : 0 < a) : S3 a ≤ T3 a := by
  refine Summable.tsum_le_tsum (fun m => ?_) (S3_summable a ha) (T3_summable a ha)
  have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    cases m with
    | zero => simp
    | succ k =>
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by norm_cast; omega
      nlinarith
  have h1 := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ (tau3 m : ℝ))
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

lemma T3_antitone {a1 a2 : ℝ} (ha1 : 0 < a1) (hle : a1 ≤ a2) : T3 a2 ≤ T3 a1 := by
  refine Summable.tsum_le_tsum (fun m => ?_) (T3_summable a2 (lt_of_lt_of_le ha1 hle))
    (T3_summable a1 ha1)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith

lemma U3_antitone {a1 a2 : ℝ} (ha1 : 0 < a1) (ha2 : a2 ≤ 1) (hle : a1 ≤ a2) : U3 a2 ≤ U3 a1 := by
  refine Summable.tsum_le_tsum (fun m => ?_)
    (U3_summable_and_upper a2 (lt_of_lt_of_le ha1 hle) ha2).1
    (U3_summable_and_upper a1 ha1 (le_trans hle ha2)).1
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith

lemma target_ge_rpow (n : ℕ) (hn : 3 ≤ n) :
    (3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3) *
      (n : ℝ) ^ ((2 : ℝ) / 3) ≤ target n := by
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    simpa using Real.log_le_log (Real.exp_pos 1) this
  have hlogpow : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) :=
    Real.one_le_rpow hlog1 (by norm_num)
  unfold target
  have hpos : 0 ≤ (3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) /
      (2 : ℝ) ^ ((5 : ℝ) / 3) := by have := zeta3_pos; positivity
  have := mul_le_mul_of_nonneg_left hlogpow hpos
  linarith [show (3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) /
      (2 : ℝ) ^ ((5 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) =
      (3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) *
      (n : ℝ) ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3) by ring,
    show (3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) /
      (2 : ℝ) ^ ((5 : ℝ) / 3) * 1 =
      (3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3) *
      (n : ℝ) ^ ((2 : ℝ) / 3) by ring]

lemma tendsto_exp_tail_T3_zero (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) * (c * t_opt n) / 2) * T3 ((c * t_opt n) / 2))
      atTop (nhds 0) := by
  have ht_zero : Tendsto (fun n : ℕ => (c / 2) * t_opt n) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (tendsto_nhdsWithin_iff.mp tendsto_t_opt_zero).1.const_mul (c / 2)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact mul_pos (by linarith) (t_opt_pos n hn)
  have hT_lim : Tendsto (fun n : ℕ => T3 ((c / 2) * t_opt n) / (n : ℝ)) atTop
      (nhds (12 / (zeta3 * (c / 2) ^ 3) * (1 / 9))) := by
    have h1 := (tendsto_T3_div 1 le_rfl).comp ht_zero
    have h2 := (tendsto_log_inv_c_t_opt (c / 2) (by linarith)).pow 2
    have hprod := (h1.mul h2).const_mul (12 / (zeta3 * (c / 2) ^ 3))
    have hlim : 12 / (zeta3 * (c / 2) ^ 3) * (1 / (1 : ℝ) ^ 3 * (1 / 3 : ℝ) ^ 2) =
        12 / (zeta3 * (c / 2) ^ 3) * (1 / 9) := by ring
    simp only [Nat.cast_one] at hprod
    rw [hlim] at hprod
    have hsmall : ∀ᶠ n : ℕ in atTop, (c / 2) * t_opt n < 1 / 2 :=
      (tendsto_nhdsWithin_iff.mp ht_zero).1.eventually (Iio_mem_nhds (by norm_num))
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hsmall] with n hn hlt
    have hlog0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have ht0 := t_opt_pos n hn
    have hmt := mu_term_t_opt n hn
    have hLpos : 0 < Real.log (1 / ((c / 2) * t_opt n)) :=
      Real.log_pos (by rw [one_lt_div (mul_pos (by linarith) ht0)]; linarith)
    set L := Real.log (1 / ((c / 2) * t_opt n))
    dsimp only [Function.comp_apply]
    rw [one_mul]
    conv_rhs => rw [← hmt]
    change 12 / (zeta3 * (c / 2) ^ 3) *
      (T3 (c / 2 * t_opt n) / (L ^ 2 / (c / 2 * t_opt n) ^ 3) * (L / Real.log (n : ℝ)) ^ 2) =
      T3 (c / 2 * t_opt n) / (3 / 4 * zeta3 * (1 / 3 * Real.log (n : ℝ)) ^ 2 / t_opt n ^ 3)
    field_simp [zeta3_pos.ne', hc.ne', ht0.ne', hlog0.ne', hLpos.ne']
    ring
  set C := (c / 3) * ((3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3))
  have hCpos : 0 < C := by have := zeta3_pos; positivity
  have hn_exp0 : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(n : ℝ) * (c * t_opt n) / 2))
      atTop (nhds 0) := by
    have hhi : Tendsto (fun n : ℕ => (256 / C ^ 4) / (n : ℝ) ^ ((5 : ℝ) / 3)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 3)).comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn0 : (0 : ℝ) < n := by positivity
    have hnt := n_mul_t_opt n (by omega)
    have hTge := target_ge_rpow n hn
    have hx_ge : C * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) * (c * t_opt n) / 2 := by
      have hrew : (n : ℝ) * (c * t_opt n) / 2 = (c / 3) * target n := by
        rw [show (n : ℝ) * (c * t_opt n) / 2 = (c / 2) * ((n : ℝ) * t_opt n) by ring, hnt]; ring
      rw [hrew]; dsimp [C]
      have := mul_le_mul_of_nonneg_left hTge (by positivity : 0 ≤ c / 3)
      linarith
    have hx_pos : 0 < (n : ℝ) * (c * t_opt n) / 2 := lt_of_lt_of_le (by positivity) hx_ge
    have hexp := exp_neg_le_div_pow4 ((n : ℝ) * (c * t_opt n) / 2) hx_pos
    rw [show -((n : ℝ) * (c * t_opt n) / 2) = -(n : ℝ) * (c * t_opt n) / 2 by ring] at hexp
    have hpow4 : (C * (n : ℝ) ^ ((2 : ℝ) / 3)) ^ 4 ≤ ((n : ℝ) * (c * t_opt n) / 2) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hx_ge 4
    have hexp2 : Real.exp (-(n : ℝ) * (c * t_opt n) / 2) ≤
        256 / (C * (n : ℝ) ^ ((2 : ℝ) / 3)) ^ 4 :=
      le_trans hexp (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow4)
    have hrpow : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 4 = (n : ℝ) ^ ((8 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    have hdiv_pow : (n : ℝ) / (n : ℝ) ^ ((8 : ℝ) / 3) = 1 / (n : ℝ) ^ ((5 : ℝ) / 3) := by
      rw [div_eq_div_iff (Real.rpow_pos_of_pos hn0 _).ne' (Real.rpow_pos_of_pos hn0 _).ne',
        one_mul, ← Real.rpow_one_add' hn0.le (by norm_num)]
      norm_num
    calc (n : ℝ) * Real.exp (-(n : ℝ) * (c * t_opt n) / 2)
        ≤ (n : ℝ) * (256 / (C * (n : ℝ) ^ ((2 : ℝ) / 3)) ^ 4) :=
          mul_le_mul_of_nonneg_left hexp2 hn0.le
      _ = (256 / C ^ 4) * ((n : ℝ) / (n : ℝ) ^ ((8 : ℝ) / 3)) := by
          rw [mul_pow, hrpow]; ring
      _ = (256 / C ^ 4) / (n : ℝ) ^ ((5 : ℝ) / 3) := by rw [hdiv_pow]; ring
  have hprod := hn_exp0.mul hT_lim
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by positivity
  rw [show (c * t_opt n) / 2 = (c / 2) * t_opt n by ring]
  field_simp [hn0.ne']

lemma tendsto_log_add_one_sq_div_rpow (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ) + 1) ^ 2 / (n : ℝ) ^ r) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (r / 2)) atTop (nhds 0) :=
    tendsto_log_div_rpow (r / 2) (by linarith)
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (r / 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
  have h3 := (h1.add h2).pow 2
  rw [add_zero, zero_pow (by norm_num : 2 ≠ 0)] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by positivity
  rw [← add_div, div_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn0.le]
  congr 2
  push_cast
  ring

noncomputable def K_cut (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 4))

lemma tendsto_SK_div_n :
    Tendsto (fun n : ℕ => (S_cap (K_cut n) : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have hhi := tendsto_log_add_one_sq_div_rpow (1 / 4) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 16] with n hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hK1 : 1 ≤ K_cut n := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
  have hKle : (K_cut n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hKlen : (K_cut n : ℝ) ≤ (n : ℝ) := by
    refine le_trans hKle ?_
    have h := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ)) (by norm_num : (1 : ℝ) / 4 ≤ 1)
    simpa using h
  have hSK := S_cap_upper (K_cut n) hK1
  have hlogK : Real.log (K_cut n : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hKlen
  have hlog0 : 0 ≤ Real.log (K_cut n : ℝ) := Real.log_nonneg (by exact_mod_cast hK1)
  have hK3 : (K_cut n : ℝ) ^ 3 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
    have := pow_le_pow_left₀ (by positivity) hKle 3
    rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn0.le] at this
    rw [show ((1 : ℝ) / 4) * ((3 : ℕ) : ℝ) = (3 : ℝ) / 4 by push_cast; ring] at this
    exact this
  have hnum : (S_cap (K_cut n) : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (n : ℝ) + 1) ^ 2 := by
    refine le_trans hSK ?_
    exact mul_le_mul hK3 (by nlinarith) (by positivity) (by positivity)
  have hdiv : (n : ℝ) ^ ((3 : ℝ) / 4) / (n : ℝ) = 1 / (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [div_eq_div_iff hn0.ne' (Real.rpow_pos_of_pos hn0 _).ne', one_mul,
      ← Real.rpow_add hn0]
    norm_num
  calc (S_cap (K_cut n) : ℝ) / (n : ℝ)
      ≤ ((n : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (n : ℝ) + 1) ^ 2) / (n : ℝ) :=
        div_le_div_of_nonneg_right hnum hn0.le
    _ = ((n : ℝ) ^ ((3 : ℝ) / 4) / (n : ℝ)) * (Real.log (n : ℝ) + 1) ^ 2 := by ring
    _ = (Real.log (n : ℝ) + 1) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 4) := by rw [hdiv]; ring

lemma tendsto_head_div_target :
    Tendsto (fun n : ℕ =>
      (Real.log 2 * ∑ m ∈ Finset.Icc 1 (K_cut n), (m : ℝ) * (tau3 m : ℝ)) / target n)
      atTop (nhds 0) := by
  set CT := (3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3)
  have hCTpos : 0 < CT := by have := zeta3_pos; positivity
  have hhi : Tendsto (fun n : ℕ => (Real.log 2 / CT) * ((Real.log (n : ℝ) + 1) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 6)))
      atTop (nhds 0) := by
    simpa using (tendsto_log_add_one_sq_div_rpow (1 / 6) (by norm_num)).const_mul (Real.log 2 / CT)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (eventually_atTop.mpr ⟨2, fun n hn => div_nonneg
      (mul_nonneg (Real.log_nonneg (by norm_num)) (Finset.sum_nonneg fun _ _ => by positivity))
      (target_pos n hn).le⟩) ?_
  filter_upwards [eventually_ge_atTop 16] with n hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hK1 : 1 ≤ K_cut n := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
  have hKle : (K_cut n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hKlen : (K_cut n : ℝ) ≤ (n : ℝ) := by
    refine le_trans hKle ?_
    have h := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ)) (by norm_num : (1 : ℝ) / 4 ≤ 1)
    simpa using h
  have hsum := sum_m_tau3_upper (K_cut n) hK1
  have hlogK : Real.log (K_cut n : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hKlen
  have hlog0 : 0 ≤ Real.log (K_cut n : ℝ) := Real.log_nonneg (by exact_mod_cast hK1)
  have hK2 : (K_cut n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have := pow_le_pow_left₀ (by positivity) hKle 2
    rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn0.le] at this
    rw [show ((1 : ℝ) / 4) * ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 by push_cast; ring] at this
    exact this
  have hnum : Real.log 2 * ∑ m ∈ Finset.Icc 1 (K_cut n), (m : ℝ) * (tau3 m : ℝ) ≤
      Real.log 2 * ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ) + 1) ^ 2) := by
    refine mul_le_mul_of_nonneg_left (le_trans hsum ?_) (Real.log_nonneg (by norm_num))
    exact mul_le_mul hK2 (by nlinarith) (by positivity) (by positivity)
  have hTge : CT * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ target n := target_ge_rpow n (by omega)
  have hdiv : (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ ((2 : ℝ) / 3) = 1 / (n : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [div_eq_div_iff (Real.rpow_pos_of_pos hn0 _).ne' (Real.rpow_pos_of_pos hn0 _).ne',
      one_mul, ← Real.rpow_add hn0]
    norm_num
  calc (Real.log 2 * ∑ m ∈ Finset.Icc 1 (K_cut n), (m : ℝ) * (tau3 m : ℝ)) / target n
      ≤ (Real.log 2 * ((n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ) + 1) ^ 2)) /
          (CT * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hTge
    _ = (Real.log 2 / CT) * (((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ ((2 : ℝ) / 3)) *
          (Real.log (n : ℝ) + 1) ^ 2) := by ring
    _ = (Real.log 2 / CT) * ((Real.log (n : ℝ) + 1) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 6)) := by
        rw [hdiv]; ring

lemma var_ratio_eventually (δ : ℝ) (hδ4 : δ ≤ 1 / 4) :
    ∀ᶠ n : ℕ in atTop,
      4 * U3 ((1 - δ) * t_opt n) / (S_cap (K_cut n) : ℝ) ^ 2 ≤ 1 / 2 := by
  have h1m : 0 < 1 - δ := by linarith
  have ht_small : ∀ᶠ n : ℕ in atTop, (1 - δ) * t_opt n ≤ 1 := by
    have h := (tendsto_nhdsWithin_iff.mp tendsto_t_opt_zero).1.const_mul (1 - δ)
    rw [mul_zero] at h
    exact (h.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ hlt => hlt.le
  have hlog_bd : ∀ᶠ n : ℕ in atTop,
      Real.log (1 / ((1 - δ) * t_opt n)) + 1 ≤ Real.log (n : ℝ) := by
    have h1 := (tendsto_log_inv_c_t_opt (1 - δ) h1m).eventually (Iio_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1 / 2))
    have h2 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop (2 : ℝ))
    filter_upwards [h1, h2] with n hn1 hn2
    dsimp only [Function.comp_apply] at hn2
    have hL0 : 0 < Real.log (n : ℝ) := by linarith
    have := (div_lt_iff₀ hL0).mp hn1
    linarith
  set CU := 4 * 4096 * 200000 / ((1 - δ) ^ 4 * (zeta3 / 12) ^ ((4 : ℝ) / 3))
  have hCU0 : 0 < CU := by have := zeta3_pos; positivity
  have hsmall_n : ∀ᶠ n : ℕ in atTop, CU / (n : ℝ) ^ ((1 : ℝ) / 6) ≤ 1 / 2 := by
    have h : Tendsto (fun n : ℕ => CU / (n : ℝ) ^ ((1 : ℝ) / 6)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop)
    exact (h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hlt => hlt.le
  filter_upwards [eventually_ge_atTop 16, ht_small, hlog_bd, hsmall_n] with n hn ht1 hlb hsn
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := by
      have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    simpa using Real.log_le_log (Real.exp_pos 1) this
  have ht0 : 0 < (1 - δ) * t_opt n := mul_pos h1m (t_opt_pos n (by omega))
  have hU := (U3_summable_and_upper ((1 - δ) * t_opt n) ht0 ht1).2
  have hKge : (n : ℝ) ^ ((1 : ℝ) / 4) / 2 ≤ (K_cut n : ℝ) := by
    have hlt : (n : ℝ) ^ ((1 : ℝ) / 4) < (K_cut n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hge2 : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have := Real.rpow_le_rpow (by norm_num) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h16p : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    linarith
  have hK1 : 1 ≤ K_cut n := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
  have hSKlo : (n : ℝ) ^ ((3 : ℝ) / 4) / 64 ≤ (S_cap (K_cut n) : ℝ) := by
    have h1 := S_cap_lower (K_cut n) hK1
    have h2 : ((n : ℝ) ^ ((1 : ℝ) / 4) / 2) ^ 3 ≤ (K_cut n : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hKge 3
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn0.le] at h2
    have hpow : ((1 : ℝ) / 4) * ((3 : ℕ) : ℝ) = (3 : ℝ) / 4 := by push_cast; ring
    rw [hpow] at h2
    linarith [show ((n : ℝ) ^ ((3 : ℝ) / 4) / 2 ^ 3) / 8 = (n : ℝ) ^ ((3 : ℝ) / 4) / 64 by ring]
  have hSKsq : (n : ℝ) ^ ((3 : ℝ) / 2) / 4096 ≤ (S_cap (K_cut n) : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hSKlo 2
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn0.le] at this
    have hpow : ((3 : ℝ) / 4) * ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 := by push_cast; ring
    rw [hpow] at this
    linarith [show (64 : ℝ) ^ 2 = 4096 by norm_num]
  have ht4 : ((1 - δ) * t_opt n) ^ 4 =
      (1 - δ) ^ 4 * (zeta3 / 12) ^ ((4 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((8 : ℝ) / 3) /
        (n : ℝ) ^ ((4 : ℝ) / 3) := by
    unfold t_opt
    have hz := zeta3_pos
    rw [mul_pow, div_pow, mul_pow,
      ← Real.rpow_natCast ((zeta3 / 12) ^ _), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((Real.log _) ^ _), ← Real.rpow_mul (by linarith),
      ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn0.le]
    rw [show ((1 : ℝ) / 3) * ((4 : ℕ) : ℝ) = (4 : ℝ) / 3 by push_cast; ring,
      show ((2 : ℝ) / 3) * ((4 : ℕ) : ℝ) = (8 : ℝ) / 3 by push_cast; ring]
    ring
  have hlog_pow : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ ((8 : ℝ) / 3) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
  have hlog_sq_le : (Real.log (1 / ((1 - δ) * t_opt n)) + 1) ^ 2 ≤ (Real.log (n : ℝ)) ^ ((8 : ℝ) / 3) := by
    have h0 : 0 ≤ Real.log (1 / ((1 - δ) * t_opt n)) + 1 := by
      have h1le : (1 : ℝ) ≤ 1 / ((1 - δ) * t_opt n) := by rw [one_le_div ht0]; exact ht1
      linarith [Real.log_nonneg h1le]
    exact le_trans (pow_le_pow_left₀ h0 hlb 2) hlog_pow
  have hUbd : U3 ((1 - δ) * t_opt n) ≤
      (200000 / ((1 - δ) ^ 4 * (zeta3 / 12) ^ ((4 : ℝ) / 3))) * (n : ℝ) ^ ((4 : ℝ) / 3) := by
    refine le_trans hU ?_
    rw [ht4]
    have hnum : (Real.log (1 / ((1 - δ) * t_opt n)) + 1) ^ 2 / (Real.log (n : ℝ)) ^ ((8 : ℝ) / 3) ≤ 1 :=
      (div_le_one (by positivity)).mpr hlog_sq_le
    have hrew : 200000 / ((1 - δ) ^ 4 * (zeta3 / 12) ^ ((4 : ℝ) / 3) * (Real.log (n : ℝ)) ^ ((8 : ℝ) / 3) /
          (n : ℝ) ^ ((4 : ℝ) / 3)) * (Real.log (1 / ((1 - δ) * t_opt n)) + 1) ^ 2 =
        (200000 / ((1 - δ) ^ 4 * (zeta3 / 12) ^ ((4 : ℝ) / 3))) * (n : ℝ) ^ ((4 : ℝ) / 3) *
          ((Real.log (1 / ((1 - δ) * t_opt n)) + 1) ^ 2 / (Real.log (n : ℝ)) ^ ((8 : ℝ) / 3)) := by
      have hz := zeta3_pos
      field_simp [h1m.ne', (Real.rpow_pos_of_pos (div_pos hz (by norm_num : (0 : ℝ) < 12)) _).ne',
        (Real.rpow_pos_of_pos (by linarith : 0 < Real.log (n : ℝ)) _).ne',
        (Real.rpow_pos_of_pos hn0 _).ne']
    rw [hrew]
    have hpos : 0 ≤ (200000 / ((1 - δ) ^ 4 * (zeta3 / 12) ^ ((4 : ℝ) / 3))) * (n : ℝ) ^ ((4 : ℝ) / 3) := by
      have := zeta3_pos; positivity
    have := mul_le_mul_of_nonneg_left hnum hpos
    linarith
  have hdiv_pow : (n : ℝ) ^ ((4 : ℝ) / 3) / (n : ℝ) ^ ((3 : ℝ) / 2) = 1 / (n : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [div_eq_div_iff (Real.rpow_pos_of_pos hn0 _).ne' (Real.rpow_pos_of_pos hn0 _).ne',
      one_mul, ← Real.rpow_add hn0]
    norm_num
  calc 4 * U3 ((1 - δ) * t_opt n) / (S_cap (K_cut n) : ℝ) ^ 2
      ≤ (4 * ((200000 / ((1 - δ) ^ 4 * (zeta3 / 12) ^ ((4 : ℝ) / 3))) * (n : ℝ) ^ ((4 : ℝ) / 3))) /
          ((n : ℝ) ^ ((3 : ℝ) / 2) / 4096) :=
        div_le_div₀ (by have := zeta3_pos; positivity) (mul_le_mul_of_nonneg_left hUbd (by norm_num))
          (by positivity) hSKsq
    _ = CU * ((n : ℝ) ^ ((4 : ℝ) / 3) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by dsimp [CU]; ring
    _ = CU / (n : ℝ) ^ ((1 : ℝ) / 6) := by rw [hdiv_pow]; ring
    _ ≤ 1 / 2 := hsn

lemma lower_bound_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1 - ε) * target n ≤ Real.log (a n : ℝ) := by
  set δ := min (ε / 10) (1 / 4 : ℝ)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have hδe : δ ≤ ε / 10 := min_le_left _ _
  have h1m : 0 < 1 - δ := by linarith
  have h1p : 0 < 1 + δ := by linarith
  set CT := (3 : ℝ) ^ ((2 : ℝ) / 3) * zeta3 ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3)
  have hCTpos : 0 < CT := by have := zeta3_pos; positivity
  have hSK_div_n := tendsto_SK_div_n
  have hhead_div := tendsto_head_div_target
  have hvar_ev := var_ratio_eventually δ hδ4
  have hcube_gt : 1 < (1 + δ) ^ 3 := by
    have hsq : 1 < (1 + δ) ^ 2 := by nlinarith
    nlinarith [show (1 + δ) ^ 3 = (1 + δ) * (1 + δ) ^ 2 by ring]
  have hcube_lt : (1 - δ) ^ 3 < 1 := by
    have hsq : (1 - δ) ^ 2 < 1 := by nlinarith
    nlinarith [show (1 - δ) ^ 3 = (1 - δ) * (1 - δ) ^ 2 by ring]
  have hmu_hi : ∀ᶠ n : ℕ in atTop, mu_inf ((1 + δ) * t_opt n) / (n : ℝ) < 1 - (1 - 1 / (1 + δ) ^ 3) / 2 := by
    have hlt : 1 / (1 + δ) ^ 3 < 1 := (div_lt_one (by positivity)).mpr hcube_gt
    exact (tendsto_mu_inf_c_t_opt (1 + δ) h1p).eventually (Iio_mem_nhds (by linarith))
  have hmu_lo : ∀ᶠ n : ℕ in atTop, 1 + (1 / (1 - δ) ^ 3 - 1) / 2 < mu_inf ((1 - δ) * t_opt n) / (n : ℝ) := by
    have hgt : 1 < 1 / (1 - δ) ^ 3 := (one_lt_div (by positivity)).mpr hcube_lt
    exact (tendsto_mu_inf_c_t_opt (1 - δ) h1m).eventually (Ioi_mem_nhds (by linarith))
  have hSK_small1 : ∀ᶠ n : ℕ in atTop, (S_cap (K_cut n) : ℝ) / (n : ℝ) < min (1 - 1 / (1 + δ) ^ 3) (1 / (1 - δ) ^ 3 - 1) / 4 := by
    have hlt1 : 0 < 1 - 1 / (1 + δ) ^ 3 := by
      have : 1 / (1 + δ) ^ 3 < 1 := (div_lt_one (by positivity)).mpr hcube_gt; linarith
    have hlt2 : 0 < 1 / (1 - δ) ^ 3 - 1 := by
      have : 1 < 1 / (1 - δ) ^ 3 := (one_lt_div (by positivity)).mpr hcube_lt; linarith
    exact hSK_div_n.eventually (Iio_mem_nhds (by positivity))
  have hSK_small2 : ∀ᶠ n : ℕ in atTop, (S_cap (K_cut n) : ℝ) / (n : ℝ) < min 1 (δ / 4) :=
    hSK_div_n.eventually (Iio_mem_nhds (lt_min zero_lt_one (by linarith)))
  have htail_small : ∀ᶠ n : ℕ in atTop,
      Real.exp (-(n : ℝ) * ((1 - δ) * t_opt n) / 2) * T3 (((1 - δ) * t_opt n) / 2) <
        min (1 / (1 - δ) ^ 3 - 1) (δ / 4) / 4 := by
    have hlt2 : 0 < 1 / (1 - δ) ^ 3 - 1 := by
      have : 1 < 1 / (1 - δ) ^ 3 := (one_lt_div (by positivity)).mpr hcube_lt; linarith
    exact (tendsto_exp_tail_T3_zero (1 - δ) h1m).eventually
      (Iio_mem_nhds (div_pos (lt_min hlt2 (by linarith)) (by norm_num)))
  have hF_lo : ∀ᶠ n : ℕ in atTop,
      1 / (3 * (1 + δ) ^ 2) - δ / 4 < F_inf ((1 + δ) * t_opt n) / target n :=
    (tendsto_F_inf_c_t_opt (1 + δ) h1p).eventually (Ioi_mem_nhds (by linarith))
  have hhead_small : ∀ᶠ n : ℕ in atTop,
      (Real.log 2 * ∑ m ∈ Finset.Icc 1 (K_cut n), (m : ℝ) * (tau3 m : ℝ)) / target n < δ / 4 :=
    hhead_div.eventually (Iio_mem_nhds (by linarith))
  have hT_big : ∀ᶠ n : ℕ in atTop, max 1 (4 * Real.log 2 / δ) < target n := by
    have hT_atTop : Tendsto target atTop atTop := by
      refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨3, target_ge_rpow⟩) ?_
      exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hCTpos
    exact hT_atTop.eventually (Filter.eventually_gt_atTop _)
  have ht_p_le1 : ∀ᶠ n : ℕ in atTop, (1 + δ) * t_opt n ≤ 1 := by
    have h := (tendsto_nhdsWithin_iff.mp tendsto_t_opt_zero).1.const_mul (1 + δ)
    rw [mul_zero] at h
    exact (h.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ hlt => hlt.le
  filter_upwards [eventually_ge_atTop 16, hvar_ev, hmu_hi, hmu_lo, hSK_small1, hSK_small2,
    htail_small, hF_lo, hhead_small, hT_big, ht_p_le1] with
    n hn hvar hmuhi hmulo hSK1 hSK2 htail hFlo hhead hTbig htp1
  have hn0 : (0 : ℝ) < n := by positivity
  have hT0 : 0 < target n := target_pos n (by omega)
  have ht0 : 0 < t_opt n := t_opt_pos n (by omega)
  have hK1 : 1 ≤ K_cut n := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
  have hKn : K_cut n ≤ n := by
    have h1 : (K_cut n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ)) (by norm_num : (1 : ℝ) / 4 ≤ 1)
      simpa using h
    exact_mod_cast le_trans h1 h2
  have hSKpos : 1 ≤ S_cap (K_cut n) := le_trans hK1 (le_S_cap (K_cut n))
  have hSKn : S_cap (K_cut n) ≤ n := by
    have hlt1 : (S_cap (K_cut n) : ℝ) / (n : ℝ) < 1 := lt_of_lt_of_le hSK2 (min_le_left _ _)
    have : (S_cap (K_cut n) : ℝ) < (n : ℝ) := (div_lt_one hn0).mp hlt1
    exact_mod_cast this.le
  set t1 := (1 - δ) * t_opt n
  set t2 := (1 + δ) * t_opt n
  have ht1_pos : 0 < t1 := mul_pos h1m ht0
  have ht1_le_t2 : t1 ≤ t2 := mul_le_mul_of_nonneg_right (by linarith) ht0.le
  have hmu_t2 : mu_fin (K_cut n) n t2 ≤ (n : ℝ) - (S_cap (K_cut n) : ℝ) / 2 := by
    have h1 := mu_fin_le_mu_inf (K_cut n) n t2 (mul_pos h1p ht0)
    have h2 : mu_inf t2 < (1 - (1 - 1 / (1 + δ) ^ 3) / 2) * (n : ℝ) := (div_lt_iff₀ hn0).mp hmuhi
    have h3 : (S_cap (K_cut n) : ℝ) < ((1 - 1 / (1 + δ) ^ 3) / 4) * (n : ℝ) := by
      have := lt_of_lt_of_le hSK1 (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      exact (div_lt_iff₀ hn0).mp this
    linarith
  have hmu_t1 : (n : ℝ) - (S_cap (K_cut n) : ℝ) / 2 ≤ mu_fin (K_cut n) n t1 := by
    have hdiff := mu_inf_sub_mu_fin_le (K_cut n) n t1 ht1_pos hKn
    have h2 : (1 + (1 / (1 - δ) ^ 3 - 1) / 2) * (n : ℝ) < mu_inf t1 := (lt_div_iff₀ hn0).mp hmulo
    have h3 : (S_cap (K_cut n) : ℝ) < ((1 / (1 - δ) ^ 3 - 1) / 4) * (n : ℝ) := by
      have := lt_of_lt_of_le hSK1 (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      exact (div_lt_iff₀ hn0).mp this
    have h4 : Real.exp (-(n : ℝ) * t1 / 2) * T3 (t1 / 2) < ((1 / (1 - δ) ^ 3 - 1) / 4) * (n : ℝ) := by
      have h4a := lt_of_lt_of_le htail (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hpos : 0 < (1 / (1 - δ) ^ 3 - 1) / 4 := by
        have : 1 < 1 / (1 - δ) ^ 3 := (one_lt_div (by positivity)).mpr hcube_lt; linarith
      have := mul_le_mul_of_nonneg_left hn1 hpos.le
      linarith
    linarith
  have hcont : ContinuousOn (mu_fin (K_cut n) n) (Set.Icc t1 t2) := by
    have hdiff : Differentiable ℝ (mu_fin (K_cut n) n) := fun x => by
      have h := (hasDerivAt_neg_mu_fin (K_cut n) n x).neg
      have hfn : -(fun y => -mu_fin (K_cut n) n y) = mu_fin (K_cut n) n := by funext y; simp
      rw [hfn] at h
      exact h.differentiableAt
    exact hdiff.continuous.continuousOn
  obtain ⟨tn, ⟨htn1, htn2⟩, hmu_eq⟩ :=
    intermediate_value_Icc' ht1_le_t2 hcont ⟨hmu_t2, hmu_t1⟩
  have htn_pos : 0 < tn := lt_of_lt_of_le ht1_pos htn1
  have htn_le1 : tn ≤ 1 := le_trans htn2 htp1
  have hvar_tn : 4 * var_fin (K_cut n) n tn / (S_cap (K_cut n) : ℝ) ^ 2 ≤ 1 / 2 := by
    have hv1 : var_fin (K_cut n) n tn ≤ U3 tn := var_fin_le_U3 (K_cut n) n tn htn_pos htn_le1
    have hv2 : U3 tn ≤ U3 t1 := U3_antitone ht1_pos htn_le1 htn1
    have hv3 : 4 * var_fin (K_cut n) n tn / (S_cap (K_cut n) : ℝ) ^ 2 ≤ 4 * U3 t1 / (S_cap (K_cut n) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans hv1 hv2) (by norm_num)) (by positivity)
    exact le_trans hv3 hvar
  have hlow := log_a_lower (K_cut n) n tn htn_pos hKn hSKn hSKpos hmu_eq hvar_tn
  have hnt_lo : (1 - δ) * (2 / 3 : ℝ) * target n ≤ (n : ℝ) * tn := by
    have h1 : (n : ℝ) * t1 ≤ (n : ℝ) * tn := mul_le_mul_of_nonneg_left htn1 hn0.le
    have h2 : (n : ℝ) * t1 = (1 - δ) * (2 / 3 : ℝ) * target n := by
      dsimp [t1]; rw [show (n : ℝ) * ((1 - δ) * t_opt n) = (1 - δ) * ((n : ℝ) * t_opt n) by ring,
        n_mul_t_opt n (by omega)]; ring
    linarith
  have hF_tn : F_inf t2 ≤ F_inf tn := F_inf_antitone htn_pos htn2
  have hF_diff := F_inf_sub_F_fin_le (K_cut n) n tn htn_pos hKn
  have hF_t2_lo : (1 / (3 * (1 + δ) ^ 2) - δ / 4) * target n ≤ F_inf t2 :=
    (le_div_iff₀ hT0).mp hFlo.le
  have hhead_bd : Real.log 2 * ∑ m ∈ Finset.Icc 1 (K_cut n), (m : ℝ) * (tau3 m : ℝ) ≤ (δ / 4) * target n :=
    (div_le_iff₀ hT0).mp hhead.le
  have htail_S3 : Real.exp (-(n : ℝ) * tn / 2) * S3 (tn / 2) ≤ (δ / 4) * target n := by
    have hnt_le : (n : ℝ) * t1 ≤ (n : ℝ) * tn := mul_le_mul_of_nonneg_left htn1 hn0.le
    have he1 : Real.exp (-(n : ℝ) * tn / 2) ≤ Real.exp (-(n : ℝ) * t1 / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hS1 : S3 (tn / 2) ≤ T3 (tn / 2) := S3_le_T3 (tn / 2) (by linarith)
    have hS2 : T3 (tn / 2) ≤ T3 (t1 / 2) := T3_antitone (by linarith) (by linarith)
    have hprod : Real.exp (-(n : ℝ) * tn / 2) * S3 (tn / 2) ≤
        Real.exp (-(n : ℝ) * t1 / 2) * T3 (t1 / 2) :=
      mul_le_mul he1 (le_trans hS1 hS2) (tsum_nonneg fun _ => by positivity) (Real.exp_pos _).le
    have htb : Real.exp (-(n : ℝ) * t1 / 2) * T3 (t1 / 2) ≤ δ / 16 := by
      have := lt_of_lt_of_le htail (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      linarith
    have hT1 : (1 : ℝ) ≤ target n := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hTbig)
    have hmul := mul_le_mul_of_nonneg_left hT1 (by linarith : 0 ≤ δ / 4)
    linarith
  have hSKt_bd : (S_cap (K_cut n) : ℝ) * tn ≤ (δ / 4) * target n := by
    have h1 : (S_cap (K_cut n) : ℝ) * tn ≤ (S_cap (K_cut n) : ℝ) * t2 :=
      mul_le_mul_of_nonneg_left htn2 (by positivity)
    have hSKd : (S_cap (K_cut n) : ℝ) ≤ (δ / 4) * (n : ℝ) :=
      (div_le_iff₀ hn0).mp (le_of_lt (lt_of_lt_of_le hSK2 (min_le_right _ _)))
    have h2 : (S_cap (K_cut n) : ℝ) * t2 ≤ (δ / 4) * ((n : ℝ) * t2) := by
      have := mul_le_mul_of_nonneg_right hSKd (mul_pos h1p ht0).le
      linarith
    have hnt2 : (n : ℝ) * t2 = (1 + δ) * (2 / 3 : ℝ) * target n := by
      dsimp [t2]; rw [show (n : ℝ) * ((1 + δ) * t_opt n) = (1 + δ) * ((n : ℝ) * t_opt n) by ring,
        n_mul_t_opt n (by omega)]; ring
    have hcoeff : (1 + δ) * (2 / 3 : ℝ) ≤ 1 := by linarith
    have h3 : (n : ℝ) * t2 ≤ target n := by
      rw [hnt2]
      have := mul_le_mul_of_nonneg_right hcoeff hT0.le
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ δ / 4)
    linarith
  have hlog2_bd : Real.log 2 ≤ (δ / 4) * target n := by
    have hlt : 4 * Real.log 2 / δ < target n := lt_of_le_of_lt (le_max_right _ _) hTbig
    have := (div_lt_iff₀ hδ0).mp hlt
    linarith
  have hinv_bd : 1 - 2 * δ ≤ 1 / (1 + δ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hexp : (1 - 2 * δ) * (1 + δ) ^ 2 = 1 - 3 * δ ^ 2 - 2 * δ ^ 3 := by ring
    have hsq0 : 0 ≤ δ ^ 2 := sq_nonneg δ
    have hcub0 : 0 ≤ δ ^ 3 := pow_nonneg hδ0.le 3
    linarith
  have hfinal_coeff : 1 - ε ≤ (1 - δ) * (2 / 3 : ℝ) + 1 / (3 * (1 + δ) ^ 2) - 5 * (δ / 4) := by
    have h1 : (1 - 2 * δ) / 3 ≤ 1 / (3 * (1 + δ) ^ 2) := by
      have hrew : 1 / (3 * (1 + δ) ^ 2) = (1 / (1 + δ) ^ 2) / 3 := by
        rw [div_div, mul_comm]
      rw [hrew]
      linarith
    linarith
  have hcomb : ((1 - δ) * (2 / 3 : ℝ) + 1 / (3 * (1 + δ) ^ 2) - 5 * (δ / 4)) * target n ≤
      Real.log (a n : ℝ) := by
    linarith
  exact le_trans (mul_le_mul_of_nonneg_right hfinal_coeff hT0.le) hcomb

end A318414Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a318414.main := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [A318414Proof.upper_bound_eventually c hc,
    A318414Proof.lower_bound_eventually c hc, Filter.eventually_ge_atTop 2] with n hup hlo hn
  have hTpos : 0 < A318414Proof.target n := A318414Proof.target_pos n hn
  change ‖Real.log (OMA.S_oeis_a318414.a n : ℝ) - A318414Proof.target n‖ ≤
    c * ‖A318414Proof.target n‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hTpos, abs_le]
  constructor <;> linarith
