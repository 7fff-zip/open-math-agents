import OMAStatements.S_oeis_a301554

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OEIS_A301554_Proof

open scoped BigOperators
open PowerSeries Filter Asymptotics

/-! ### Section 1: Odd Inverse Squares Series and Log Series -/

lemma sum_range_two_mul (f : ℕ → ℝ) (R : ℕ) :
    ∑ k ∈ Finset.range (2 * R), f k =
      (∑ r ∈ Finset.range R, f (2 * r)) + (∑ r ∈ Finset.range R, f (2 * r + 1)) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [show 2 * (R + 1) = 2 * R + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

lemma tendsto_odd_inv_sq :
    Tendsto (fun R : ℕ => ∑ r ∈ Finset.range R, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 2)
      atTop (nhds (Real.pi ^ 2 / 8)) := by
  have hzeta := hasSum_zeta_two.tendsto_sum_nat
  have h2 : Tendsto (fun R : ℕ => ∑ k ∈ Finset.range (2 * R), (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (nhds (Real.pi ^ 2 / 6)) :=
    hzeta.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩))
  have hsub : Tendsto (fun R : ℕ =>
      (∑ k ∈ Finset.range (2 * R), (1 : ℝ) / (k : ℝ) ^ 2) -
        (1 / 4 : ℝ) * (∑ r ∈ Finset.range R, (1 : ℝ) / (r : ℝ) ^ 2))
      atTop (nhds (Real.pi ^ 2 / 6 - (1 / 4 : ℝ) * (Real.pi ^ 2 / 6))) :=
    h2.sub (hzeta.const_mul (1 / 4 : ℝ))
  have hval : Real.pi ^ 2 / 6 - (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 8 := by ring
  rw [hval] at hsub
  refine hsub.congr (fun R => ?_)
  rw [sum_range_two_mul]
  have heven : ∑ r ∈ Finset.range R, (1 : ℝ) / ((2 * r : ℕ) : ℝ) ^ 2 =
      (1 / 4 : ℝ) * ∑ r ∈ Finset.range R, (1 : ℝ) / (r : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    push_cast
    ring
  linarith

lemma sum_odd_inv_sq_le (R : ℕ) :
    ∑ r ∈ Finset.range R, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 2 ≤ Real.pi ^ 2 / 8 := by
  have hmono : Monotone (fun N : ℕ => ∑ r ∈ Finset.range N, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 2) := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun _ _ _ => by positivity)
  exact hmono.ge_of_tendsto tendsto_odd_inv_sq R

lemma log_one_add_div_one_sub_bounds (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (R : ℕ) :
    2 * ∑ r ∈ Finset.range R, u ^ (2 * r + 1) / (2 * r + 1 : ℝ) ≤
        Real.log ((1 + u) / (1 - u)) ∧
      Real.log ((1 + u) / (1 - u)) -
        2 * ∑ r ∈ Finset.range R, u ^ (2 * r + 1) / (2 * r + 1 : ℝ) ≤
        2 * u ^ (2 * R + 1) / (1 - u ^ 2) := by
  let g : ℝ → ℝ := fun x =>
    Real.log (1 + x) - Real.log (1 - x) -
      2 * ∑ r ∈ Finset.range R, x ^ (2 * r + 1) / (2 * r + 1 : ℝ)
  have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt g (2 * x ^ (2 * R) / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hx2 : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log (ne_of_gt hx1)
    have h2 : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - x)) x := by
      simpa [neg_div] using ((hasDerivAt_id x).const_sub 1).log (ne_of_gt hx2)
    have h3 : HasDerivAt (fun t => ∑ r ∈ Finset.range R, t ^ (2 * r + 1) / (2 * r + 1 : ℝ))
        (∑ r ∈ Finset.range R, x ^ (2 * r)) x := by
      have hterm : ∀ r ∈ Finset.range R,
          HasDerivAt (fun t : ℝ => t ^ (2 * r + 1) / (2 * r + 1 : ℝ)) (x ^ (2 * r)) x := by
        intro r _
        have hpos : (2 * r + 1 : ℝ) ≠ 0 := by positivity
        have hp := (hasDerivAt_pow (2 * r + 1) x).div_const (2 * r + 1 : ℝ)
        have hderiv : ((2 * r + 1 : ℕ) : ℝ) * x ^ (2 * r + 1 - 1) / (2 * r + 1 : ℝ) = x ^ (2 * r) := by
          simp only [Nat.add_sub_cancel]
          push_cast
          rw [mul_div_cancel_left₀ _ hpos]
        rw [← hderiv]
        exact hp
      exact HasDerivAt.fun_sum hterm
    have hall := (h1.sub h2).sub (h3.const_mul 2)
    have hgeom : (1 - x ^ 2) * ∑ r ∈ Finset.range R, x ^ (2 * r) = 1 - x ^ (2 * R) := by
      have := geom_sum_mul (x ^ 2) R
      have hpow : ∀ r, (x ^ 2) ^ r = x ^ (2 * r) := fun r => by rw [← pow_mul]
      simp_rw [hpow] at this
      linarith
    have hne1 : 1 + x ≠ 0 := ne_of_gt hx1
    have hne2 : 1 - x ≠ 0 := ne_of_gt hx2
    have hne3 : 1 - x ^ 2 ≠ 0 := by nlinarith
    have h12 : 1 / (1 + x) - -1 / (1 - x) = 2 / (1 - x ^ 2) := by
      field_simp [hne1, hne2, hne3]; ring
    have hd_eq : 1 / (1 + x) - -1 / (1 - x) - 2 * ∑ r ∈ Finset.range R, x ^ (2 * r) =
        2 * x ^ (2 * R) / (1 - x ^ 2) := by
      rw [h12]
      field_simp [hne3]
      linarith [hgeom]
    rw [← hd_eq]
    exact hall
  have hg_cont : ContinuousOn g (Set.Icc 0 u) :=
    fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
  have hmvt := exists_hasDerivAt_eq_slope g (fun x => 2 * x ^ (2 * R) / (1 - x ^ 2)) hu0 hg_cont
    (fun x hx => hg_deriv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  rcases hmvt with ⟨c, ⟨hc0, hcu⟩, hslope⟩
  have hg0 : g 0 = 0 := by
    simp [g, pow_succ]
  have hgu : g u = u * (2 * c ^ (2 * R) / (1 - c ^ 2)) := by
    rw [hg0, sub_zero, sub_zero] at hslope
    rw [eq_div_iff (ne_of_gt hu0)] at hslope
    linarith [hslope]
  have hlog : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
    Real.log_div (by linarith) (by linarith)
  have hc1 : 0 < 1 - c ^ 2 := by nlinarith
  have hu2 : 0 < 1 - u ^ 2 := by nlinarith
  have hge0 : 0 ≤ g u := by
    rw [hgu]
    positivity
  have hle : g u ≤ 2 * u ^ (2 * R + 1) / (1 - u ^ 2) := by
    rw [hgu]
    have hcpow : c ^ (2 * R) ≤ u ^ (2 * R) := pow_le_pow_left₀ (le_of_lt hc0) (le_of_lt hcu) _
    have hden : 1 - u ^ 2 ≤ 1 - c ^ 2 := by nlinarith
    have hfrac : 2 * c ^ (2 * R) / (1 - c ^ 2) ≤ 2 * u ^ (2 * R) / (1 - u ^ 2) := by
      exact div_le_div₀ (by positivity) (by nlinarith) hu2 hden
    calc u * (2 * c ^ (2 * R) / (1 - c ^ 2))
        ≤ u * (2 * u ^ (2 * R) / (1 - u ^ 2)) := mul_le_mul_of_nonneg_left hfrac (le_of_lt hu0)
      _ = 2 * u ^ (2 * R + 1) / (1 - u ^ 2) := by rw [pow_succ]; ring
  constructor
  · dsimp [g] at hge0; linarith [hlog]
  · dsimp [g] at hle; linarith [hlog]

/-! ### Section 2: Elementary Exponential, Log, and Divisor Sum Bounds -/

lemma one_sub_exp_neg_ge (s : ℝ) (hs : 0 < s) : s / (1 + s) ≤ 1 - Real.exp (-s) := by
  have hexp : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have h1 : Real.exp (-s) ≤ 1 / (1 + s) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) hexp
  have h2 : 1 - 1 / (1 + s) = s / (1 + s) := by field_simp [show (1 + s : ℝ) ≠ 0 by linarith]; ring
  linarith

lemma neg_log_one_sub_exp_neg_le (s : ℝ) (hs : 0 < s) :
    -Real.log (1 - Real.exp (-s)) ≤ Real.log (1 + 1 / s) := by
  have hpos : 0 < 1 - Real.exp (-s) := by
    have : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have h1 : (1 - Real.exp (-s))⁻¹ ≤ 1 + 1 / s := by
    have hge := one_sub_exp_neg_ge s hs
    have hinv : (1 - Real.exp (-s))⁻¹ ≤ (s / (1 + s))⁻¹ := inv_anti₀ (by positivity) hge
    have heq : (s / (1 + s))⁻¹ = 1 + 1 / s := by field_simp [ne_of_gt hs]; ring
    linarith
  rw [← Real.log_inv]
  exact Real.log_le_log (inv_pos.mpr hpos) h1

lemma neg_log_one_sub_exp_neg_ge (s : ℝ) (hs : 0 < s) :
    Real.log (1 / s) ≤ -Real.log (1 - Real.exp (-s)) := by
  have hpos : 0 < 1 - Real.exp (-s) := by
    have : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hle : 1 - Real.exp (-s) ≤ s := by linarith [Real.add_one_le_exp (-s)]
  rw [← Real.log_inv, one_div]
  exact Real.log_le_log (inv_pos.mpr hs) (inv_anti₀ hpos hle)

lemma sum_inv_exp_sub_one_le (N : ℕ) (s : ℝ) (hs : 0 < s) :
    ∑ a ∈ Finset.Icc 1 N, 1 / (Real.exp ((a : ℝ) * s) - 1) ≤
      (1 + Real.log (1 + 1 / s)) / s := by
  have hstep : ∀ a : ℕ, 2 ≤ a →
      s / (Real.exp ((a : ℝ) * s) - 1) ≤
        Real.log (1 - Real.exp (-((a : ℝ) * s))) - Real.log (1 - Real.exp (-(((a - 1 : ℕ) : ℝ) * s))) := by
    intro a ha
    have ha1 : (1 : ℝ) ≤ (a - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ a - 1)
    have ha2r : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have hA : 0 < 1 - Real.exp (-((a : ℝ) * s)) := by
      have : Real.exp (-((a : ℝ) * s)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      linarith
    have hB : 0 < 1 - Real.exp (-(((a - 1 : ℕ) : ℝ) * s)) := by
      have : Real.exp (-(((a - 1 : ℕ) : ℝ) * s)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hB hA)
    rw [Real.log_div (ne_of_gt hB) (ne_of_gt hA)] at hlog
    have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    have hdiff : (1 - Real.exp (-((a : ℝ) * s))) - (1 - Real.exp (-(((a - 1 : ℕ) : ℝ) * s))) =
        Real.exp (-((a : ℝ) * s)) * (Real.exp s - 1) := by
      rw [hcast]
      have : -(((a : ℝ) - 1) * s) = -((a : ℝ) * s) + s := by ring
      rw [this, Real.exp_add]
      ring
    have hident : (1 - Real.exp (-(((a - 1 : ℕ) : ℝ) * s))) / (1 - Real.exp (-((a : ℝ) * s))) - 1 =
        -(Real.exp s - 1) / (Real.exp ((a : ℝ) * s) - 1) := by
      have hne1 : 1 - Real.exp (-((a : ℝ) * s)) ≠ 0 := ne_of_gt hA
      have hne2 : Real.exp ((a : ℝ) * s) - 1 ≠ 0 := by
        have : 1 < Real.exp ((a : ℝ) * s) := Real.one_lt_exp_iff.mpr (by nlinarith)
        linarith
      have hexpmul : Real.exp (-((a : ℝ) * s)) * (Real.exp ((a : ℝ) * s) - 1) =
          1 - Real.exp (-((a : ℝ) * s)) := by
        rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [div_sub_one hne1]
      rw [show (1 - Real.exp (-(((a - 1 : ℕ) : ℝ) * s))) - (1 - Real.exp (-((a : ℝ) * s))) =
          -(Real.exp (-((a : ℝ) * s)) * (Real.exp s - 1)) by linarith [hdiff]]
      field_simp [hne1, hne2]
      rw [← hexpmul]; ring
    have hexps : s ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
    have hden : 0 < Real.exp ((a : ℝ) * s) - 1 := by
      have : 1 < Real.exp ((a : ℝ) * s) := Real.one_lt_exp_iff.mpr (by nlinarith)
      linarith
    have hle : s / (Real.exp ((a : ℝ) * s) - 1) ≤ (Real.exp s - 1) / (Real.exp ((a : ℝ) * s) - 1) :=
      div_le_div_of_nonneg_right hexps (le_of_lt hden)
    rw [neg_div] at hident
    linarith [hlog, hident, hle]
  have hsum : ∑ a ∈ Finset.Icc 1 N, s / (Real.exp ((a : ℝ) * s) - 1) ≤ 1 + Real.log (1 + 1 / s) := by
    cases N with
    | zero =>
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      have : 0 ≤ Real.log (1 + 1 / s) := Real.log_nonneg (by linarith [div_pos one_pos hs])
      linarith
    | succ N =>
      have hsplit : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have ha1 : s / (Real.exp ((1 : ℕ) * s) - 1) ≤ 1 := by
        simp only [Nat.cast_one, one_mul]
        have hden : 0 < Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
        rw [div_le_one hden]
        linarith [Real.add_one_le_exp s]
      have htel : ∑ a ∈ Finset.Icc 2 (N + 1),
          (Real.log (1 - Real.exp (-((a : ℝ) * s))) -
            Real.log (1 - Real.exp (-(((a - 1 : ℕ) : ℝ) * s)))) =
          Real.log (1 - Real.exp (-(((N + 1 : ℕ) : ℝ) * s))) -
            Real.log (1 - Real.exp (-((1 : ℕ) * s))) := by
        clear ha1 hsplit hstep
        induction N with
        | zero => simp
        | succ N ih =>
          rw [show Finset.Icc 2 (N + 1 + 1) = insert (N + 2) (Finset.Icc 2 (N + 1)) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp), ih]
          change Real.log (1 - Real.exp (-(((N + 2 : ℕ) : ℝ) * s))) -
              Real.log (1 - Real.exp (-(((N + 1 : ℕ) : ℝ) * s))) +
              (Real.log (1 - Real.exp (-(((N + 1 : ℕ) : ℝ) * s))) -
                Real.log (1 - Real.exp (-((1 : ℕ) * s)))) =
            Real.log (1 - Real.exp (-(((N + 2 : ℕ) : ℝ) * s))) -
              Real.log (1 - Real.exp (-((1 : ℕ) * s)))
          ring
      have h2 : ∑ a ∈ Finset.Icc 2 (N + 1), s / (Real.exp ((a : ℝ) * s) - 1) ≤
          Real.log (1 - Real.exp (-(((N + 1 : ℕ) : ℝ) * s))) -
            Real.log (1 - Real.exp (-s)) := by
        calc ∑ a ∈ Finset.Icc 2 (N + 1), s / (Real.exp ((a : ℝ) * s) - 1)
            ≤ ∑ a ∈ Finset.Icc 2 (N + 1),
                (Real.log (1 - Real.exp (-((a : ℝ) * s))) -
                  Real.log (1 - Real.exp (-(((a - 1 : ℕ) : ℝ) * s)))) :=
              Finset.sum_le_sum (fun a ha => hstep a (Finset.mem_Icc.mp ha).1)
          _ = Real.log (1 - Real.exp (-(((N + 1 : ℕ) : ℝ) * s))) - Real.log (1 - Real.exp (-s)) := by
              rw [htel]; simp
      have hlogneg : Real.log (1 - Real.exp (-(((N + 1 : ℕ) : ℝ) * s))) ≤ 0 := by
        apply Real.log_nonpos
        · have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) * s := by positivity
          have : Real.exp (-(((N + 1 : ℕ) : ℝ) * s)) < 1 :=
            Real.exp_lt_one_iff.mpr (by linarith)
          linarith
        · linarith [Real.exp_pos (-(((N + 1 : ℕ) : ℝ) * s))]
      linarith [ha1, h2, hlogneg, neg_log_one_sub_exp_neg_le s hs]
  rw [le_div_iff₀ hs, Finset.sum_mul]
  have heq : ∑ a ∈ Finset.Icc 1 N, 1 / (Real.exp ((a : ℝ) * s) - 1) * s =
      ∑ a ∈ Finset.Icc 1 N, s / (Real.exp ((a : ℝ) * s) - 1) :=
    Finset.sum_congr rfl (fun a _ => by ring)
  rw [heq]
  exact hsum

lemma sum_inv_exp_sub_one_ge (K : ℕ) (s : ℝ) (hs : 0 < s) :
    (Real.log (1 / s) + Real.log (1 - Real.exp (-((K + 1 : ℕ) : ℝ) * s))) / s ≤
      ∑ a ∈ Finset.Icc 1 K, 1 / (Real.exp ((a : ℝ) * s) - 1) := by
  have hstep : ∀ a : ℕ, 1 ≤ a →
      Real.log (1 - Real.exp (-(((a + 1 : ℕ) : ℝ) * s))) - Real.log (1 - Real.exp (-((a : ℝ) * s))) ≤
        s / (Real.exp ((a : ℝ) * s) - 1) := by
    intro a ha
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hA : 0 < 1 - Real.exp (-(((a + 1 : ℕ) : ℝ) * s)) := by
      have : Real.exp (-(((a + 1 : ℕ) : ℝ) * s)) < 1 := Real.exp_lt_one_iff.mpr (by push_cast; nlinarith)
      linarith
    have hB : 0 < 1 - Real.exp (-((a : ℝ) * s)) := by
      have : Real.exp (-((a : ℝ) * s)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hA hB)
    rw [Real.log_div (ne_of_gt hA) (ne_of_gt hB)] at hlog
    have hident : (1 - Real.exp (-(((a + 1 : ℕ) : ℝ) * s))) / (1 - Real.exp (-((a : ℝ) * s))) - 1 =
        (1 - Real.exp (-s)) / (Real.exp ((a : ℝ) * s) - 1) := by
      have hne1 : 1 - Real.exp (-((a : ℝ) * s)) ≠ 0 := ne_of_gt hB
      have hden : 0 < Real.exp ((a : ℝ) * s) - 1 := by
        have : 1 < Real.exp ((a : ℝ) * s) := Real.one_lt_exp_iff.mpr (by nlinarith)
        linarith
      have hne2 : Real.exp ((a : ℝ) * s) - 1 ≠ 0 := ne_of_gt hden
      have hexp1 : Real.exp (-(((a + 1 : ℕ) : ℝ) * s)) = Real.exp (-((a : ℝ) * s)) * Real.exp (-s) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hexpmul : Real.exp (-((a : ℝ) * s)) * (Real.exp ((a : ℝ) * s) - 1) =
          1 - Real.exp (-((a : ℝ) * s)) := by
        rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hexp0 : Real.exp (-((a : ℝ) * s)) * Real.exp ((a : ℝ) * s) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [div_sub_one hne1, hexp1, ← hexpmul]
      field_simp [ne_of_gt (Real.exp_pos _), hne2]
      linarith [hexp0]
    have hle : (1 - Real.exp (-s)) / (Real.exp ((a : ℝ) * s) - 1) ≤ s / (Real.exp ((a : ℝ) * s) - 1) := by
      have hden : 0 < Real.exp ((a : ℝ) * s) - 1 := by
        have : 1 < Real.exp ((a : ℝ) * s) := Real.one_lt_exp_iff.mpr (by nlinarith)
        linarith
      exact div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (-s)]) (le_of_lt hden)
    linarith [hlog, hident]
  have htel : ∑ a ∈ Finset.Icc 1 K,
      (Real.log (1 - Real.exp (-(((a + 1 : ℕ) : ℝ) * s))) -
        Real.log (1 - Real.exp (-((a : ℝ) * s)))) =
      Real.log (1 - Real.exp (-(((K + 1 : ℕ) : ℝ) * s))) - Real.log (1 - Real.exp (-s)) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), ih]
      ring
  have hsum : Real.log (1 / s) + Real.log (1 - Real.exp (-((K + 1 : ℕ) : ℝ) * s)) ≤
      ∑ a ∈ Finset.Icc 1 K, s / (Real.exp ((a : ℝ) * s) - 1) := by
    have h1 : ∑ a ∈ Finset.Icc 1 K,
          (Real.log (1 - Real.exp (-(((a + 1 : ℕ) : ℝ) * s))) -
            Real.log (1 - Real.exp (-((a : ℝ) * s)))) ≤
        ∑ a ∈ Finset.Icc 1 K, s / (Real.exp ((a : ℝ) * s) - 1) :=
      Finset.sum_le_sum (fun a ha => hstep a (Finset.mem_Icc.mp ha).1)
    rw [htel] at h1
    rw [neg_mul]
    linarith [neg_log_one_sub_exp_neg_ge s hs]
  rw [div_le_iff₀ hs, Finset.sum_mul]
  have heq : ∑ a ∈ Finset.Icc 1 K, 1 / (Real.exp ((a : ℝ) * s) - 1) * s =
      ∑ a ∈ Finset.Icc 1 K, s / (Real.exp ((a : ℝ) * s) - 1) :=
    Finset.sum_congr rfl (fun a _ => by ring)
  rw [heq]
  exact hsum

/-- Auxiliary function H(x) = log(1 - e^{-x}) - x / (e^x - 1) with H'(x) = x e^x / (e^x - 1)^2. -/
noncomputable def Hfun (x : ℝ) : ℝ :=
  Real.log (1 - Real.exp (-x)) - x / (Real.exp x - 1)

lemma hasDerivAt_Hfun (x : ℝ) (hx : 0 < x) :
    HasDerivAt Hfun (x * Real.exp x / (Real.exp x - 1) ^ 2) x := by
  have hexp1 : 0 < Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hneg1 : 0 < 1 - Real.exp (-x) := by
    have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have h1 : HasDerivAt (fun t => Real.log (1 - Real.exp (-t)))
      (Real.exp (-x) / (1 - Real.exp (-x))) x := by
    have ha : HasDerivAt (fun t => 1 - Real.exp (-t)) (Real.exp (-x)) x := by
      have := (hasDerivAt_neg x).exp.const_sub 1
      simpa using this
    exact ha.log (ne_of_gt hneg1)
  have h2 : HasDerivAt (fun t => t / (Real.exp t - 1))
      ((1 * (Real.exp x - 1) - x * Real.exp x) / (Real.exp x - 1) ^ 2) x := by
    have hb : HasDerivAt (fun t => Real.exp t - 1) (Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).sub_const 1
    exact (hasDerivAt_id x).div hb (ne_of_gt hexp1)
  have hall := h1.sub h2
  have hne1 : 1 - Real.exp (-x) ≠ 0 := ne_of_gt hneg1
  have hne2 : Real.exp x - 1 ≠ 0 := ne_of_gt hexp1
  have hmul : Real.exp (-x) * (Real.exp x - 1) = 1 - Real.exp (-x) := by
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hd_eq : Real.exp (-x) / (1 - Real.exp (-x)) -
      (1 * (Real.exp x - 1) - x * Real.exp x) / (Real.exp x - 1) ^ 2 =
      x * Real.exp x / (Real.exp x - 1) ^ 2 := by
    rw [← hmul]
    field_simp [ne_of_gt (Real.exp_pos (-x)), hne2]
    ring
  rw [← hd_eq]
  exact hall

lemma exp_sub_one_sub_mul_le_zero (x : ℝ) (hx : 0 ≤ x) :
    Real.exp x - 1 - x * Real.exp x - x ≤ 0 := by
  have hmono : AntitoneOn (fun t => Real.exp t - 1 - t * Real.exp t - t) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · fun_prop
    · intro t _
      exact (((Real.hasDerivAt_exp t).sub_const 1).sub
        ((hasDerivAt_id t).mul (Real.hasDerivAt_exp t))).sub (hasDerivAt_id t) |>.differentiableAt.differentiableWithinAt
    · intro t ht
      have hd : HasDerivAt (fun s => Real.exp s - 1 - s * Real.exp s - s)
          (-t * Real.exp t - 1) t := by
        have h := (((Real.hasDerivAt_exp t).sub_const 1).sub
          ((hasDerivAt_id t).mul (Real.hasDerivAt_exp t))).sub (hasDerivAt_id t)
        rw [show -t * Real.exp t - 1 = Real.exp t - (1 * Real.exp t + t * Real.exp t) - 1 by ring]
        exact h
      rw [hd.deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
      nlinarith [Real.exp_pos t]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have := hmono h0 hx hx
  simpa using this

lemma Hfun_deriv_antitone :
    AntitoneOn (fun x => x * Real.exp x / (Real.exp x - 1) ^ 2) (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro x hx
    have hpos : 0 < Real.exp x - 1 := by linarith [Real.add_one_le_exp x, Set.mem_Ioi.mp hx]
    exact (((continuousAt_id.mul Real.continuous_exp.continuousAt).div
      ((Real.continuous_exp.continuousAt.sub continuousAt_const).pow 2)
      (pow_ne_zero 2 (ne_of_gt hpos)))).continuousWithinAt
  · intro x hx
    have hx0 : 0 < x := by simpa using hx
    have hpos : 0 < Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
    exact (((hasDerivAt_id x).mul (Real.hasDerivAt_exp x)).div
      (((Real.hasDerivAt_exp x).sub_const 1).pow 2)
      (pow_ne_zero 2 (ne_of_gt hpos))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx0 : 0 < x := by simpa using hx
    have hpos : 0 < Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
    have hnum : HasDerivAt (fun t => t * Real.exp t) ((1 + x) * Real.exp x) x := by
      have h := (hasDerivAt_id x).mul (Real.hasDerivAt_exp x)
      rw [show (1 + x) * Real.exp x = 1 * Real.exp x + x * Real.exp x by ring]
      exact h
    have hden : HasDerivAt (fun t => (Real.exp t - 1) ^ 2) (2 * (Real.exp x - 1) * Real.exp x) x := by
      have h := ((Real.hasDerivAt_exp x).sub_const 1).pow 2
      rw [show 2 * (Real.exp x - 1) * Real.exp x = (2 : ℕ) * (Real.exp x - 1) ^ (2 - 1) * Real.exp x by norm_num]
      exact h
    have hd := hnum.fun_div hden (pow_ne_zero 2 (ne_of_gt hpos))
    rw [hd.deriv]
    have hle : ((1 + x) * Real.exp x * (Real.exp x - 1) ^ 2 -
        x * Real.exp x * (2 * (Real.exp x - 1) * Real.exp x)) =
        Real.exp x * (Real.exp x - 1) * (Real.exp x - 1 - x * Real.exp x - x) := by ring
    rw [hle]
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt (Real.exp_pos x)) (le_of_lt hpos))
        (exp_sub_one_sub_mul_le_zero x (le_of_lt hx0))
    · positivity

lemma Hfun_neg (x : ℝ) (hx : 0 < x) : Hfun x < 0 := by
  dsimp [Hfun]
  have h1 : Real.log (1 - Real.exp (-x)) < 0 := by
    apply Real.log_neg
    · have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    · linarith [Real.exp_pos (-x)]
  have h2 : 0 < x / (Real.exp x - 1) := div_pos hx (by linarith [Real.add_one_le_exp x])
  linarith

lemma sq_mul_exp_le_exp_sub_one_sq (s : ℝ) (hs : 0 < s) :
    s ^ 2 * Real.exp s ≤ (Real.exp s - 1) ^ 2 := by
  have hmono : MonotoneOn (fun u => Real.exp u - Real.exp (-u) - 2 * u) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · intro u _
      exact (((Real.hasDerivAt_exp u).sub ((hasDerivAt_neg u).exp)).sub
        ((hasDerivAt_id u).const_mul 2)).differentiableAt.differentiableWithinAt
    · intro u _
      have hd : HasDerivAt (fun t => Real.exp t - Real.exp (-t) - 2 * t)
          (Real.exp u + Real.exp (-u) - 2) u := by
        have h := ((Real.hasDerivAt_exp u).sub ((hasDerivAt_neg u).exp)).sub
          ((hasDerivAt_id u).const_mul 2)
        rw [show Real.exp u + Real.exp (-u) - 2 = Real.exp u - Real.exp (-u) * (-1) - 2 * 1 by ring]
        exact h
      rw [hd.deriv]
      have hsq : Real.exp u + Real.exp (-u) - 2 = (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := by
        have h1 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-(u / 2)) * Real.exp (-(u / 2)) = Real.exp (-u) := by
          rw [← Real.exp_add]; congr 1; ring
        have h3 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
          rw [← Real.exp_add]; simp
        nlinarith
      rw [hsq]
      exact sq_nonneg _
  have hhalf : 0 ≤ Real.exp (s / 2) - Real.exp (-(s / 2)) - 2 * (s / 2) := by
    have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
    have h1 := hmono h0 (show (0 : ℝ) ≤ s / 2 by linarith) (by linarith)
    simp only [Real.exp_zero, neg_zero, sub_self, mul_zero] at h1
    linarith
  have hmul : s * Real.exp (s / 2) ≤ Real.exp s - 1 := by
    have h1 : s ≤ Real.exp (s / 2) - Real.exp (-(s / 2)) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (s / 2)))
    have h3 : (Real.exp (s / 2) - Real.exp (-(s / 2))) * Real.exp (s / 2) = Real.exp s - 1 := by
      rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
      have : s / 2 + s / 2 = s := by ring
      have : -(s / 2) + s / 2 = 0 := by ring
      simp [*]
    linarith
  have hsq : (s * Real.exp (s / 2)) ^ 2 ≤ (Real.exp s - 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmul 2
  have heq : (s * Real.exp (s / 2)) ^ 2 = s ^ 2 * Real.exp s := by
    rw [mul_pow, sq (Real.exp (s / 2)), ← Real.exp_add]
    congr 1; congr 1; ring
  linarith

lemma Hfun_sub_bounds (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    (y * Real.exp y / (Real.exp y - 1) ^ 2) * (y - x) ≤ Hfun y - Hfun x ∧
      Hfun y - Hfun x ≤ (x * Real.exp x / (Real.exp x - 1) ^ 2) * (y - x) := by
  have hcont : ContinuousOn Hfun (Set.Icc x y) :=
    fun t ht => (hasDerivAt_Hfun t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt
  have hmvt := exists_hasDerivAt_eq_slope Hfun (fun t => t * Real.exp t / (Real.exp t - 1) ^ 2) hxy hcont
    (fun t ht => hasDerivAt_Hfun t (lt_trans hx ht.1))
  rcases hmvt with ⟨c, ⟨hxc, hcy⟩, hslope⟩
  have h1 : y * Real.exp y / (Real.exp y - 1) ^ 2 ≤ c * Real.exp c / (Real.exp c - 1) ^ 2 :=
    Hfun_deriv_antitone (lt_trans hx hxc) (lt_trans hx hxy) (le_of_lt hcy)
  have h2 : c * Real.exp c / (Real.exp c - 1) ^ 2 ≤ x * Real.exp x / (Real.exp x - 1) ^ 2 :=
    Hfun_deriv_antitone hx (lt_trans hx hxc) (le_of_lt hxc)
  have hsub : Hfun y - Hfun x = (c * Real.exp c / (Real.exp c - 1) ^ 2) * (y - x) := by
    rw [eq_div_iff (ne_of_gt (sub_pos.mpr hxy))] at hslope
    linarith
  rw [hsub]
  exact ⟨mul_le_mul_of_nonneg_right h1 (by linarith), mul_le_mul_of_nonneg_right h2 (by linarith)⟩

lemma sum_mul_exp_div_sq_le (M : ℕ) (s : ℝ) (hs : 0 < s) :
    ∑ a ∈ Finset.Icc 1 M, (a : ℝ) * Real.exp ((a : ℝ) * s) / (Real.exp ((a : ℝ) * s) - 1) ^ 2 ≤
      (2 + Real.log (1 + 1 / s)) / s ^ 2 := by
  have hsum : ∑ a ∈ Finset.Icc 1 M,
      ((a : ℝ) * s * Real.exp ((a : ℝ) * s) / (Real.exp ((a : ℝ) * s) - 1) ^ 2) * s ≤
      2 + Real.log (1 + 1 / s) := by
    cases M with
    | zero =>
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      have : 0 ≤ Real.log (1 + 1 / s) := Real.log_nonneg (by linarith [div_pos one_pos hs])
      linarith
    | succ M =>
      have hsplit : Finset.Icc 1 (M + 1) = insert 1 (Finset.Icc 2 (M + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have ha1 : ((1 : ℕ) * s * Real.exp ((1 : ℕ) * s) / (Real.exp ((1 : ℕ) * s) - 1) ^ 2) * s ≤ 1 := by
        simp only [Nat.cast_one, one_mul]
        have hpos : 0 < (Real.exp s - 1) ^ 2 := pow_pos (by linarith [Real.add_one_le_exp s]) 2
        have heq : s * Real.exp s / (Real.exp s - 1) ^ 2 * s = s ^ 2 * Real.exp s / (Real.exp s - 1) ^ 2 := by ring
        rw [heq, div_le_one hpos]
        exact sq_mul_exp_le_exp_sub_one_sq s hs
      have htel : ∑ a ∈ Finset.Icc 2 (M + 1),
          (Hfun ((a : ℝ) * s) - Hfun (((a - 1 : ℕ) : ℝ) * s)) =
          Hfun (((M + 1 : ℕ) : ℝ) * s) - Hfun s := by
        clear ha1 hsplit
        induction M with
        | zero => simp
        | succ M ih =>
          rw [show Finset.Icc 2 (M + 1 + 1) = insert (M + 2) (Finset.Icc 2 (M + 1)) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp), ih]
          change Hfun (((M + 2 : ℕ) : ℝ) * s) - Hfun (((M + 1 : ℕ) : ℝ) * s) +
              (Hfun (((M + 1 : ℕ) : ℝ) * s) - Hfun s) =
            Hfun (((M + 2 : ℕ) : ℝ) * s) - Hfun s
          ring
      have h2 : ∑ a ∈ Finset.Icc 2 (M + 1),
          ((a : ℝ) * s * Real.exp ((a : ℝ) * s) / (Real.exp ((a : ℝ) * s) - 1) ^ 2) * s ≤
          Hfun (((M + 1 : ℕ) : ℝ) * s) - Hfun s := by
        calc ∑ a ∈ Finset.Icc 2 (M + 1),
              ((a : ℝ) * s * Real.exp ((a : ℝ) * s) / (Real.exp ((a : ℝ) * s) - 1) ^ 2) * s
            ≤ ∑ a ∈ Finset.Icc 2 (M + 1), (Hfun ((a : ℝ) * s) - Hfun (((a - 1 : ℕ) : ℝ) * s)) := by
              refine Finset.sum_le_sum (fun a ha => ?_)
              have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha).1
              have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
              have hx : 0 < ((a - 1 : ℕ) : ℝ) * s := by
                have : (1 : ℝ) ≤ (a - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ a - 1)
                nlinarith
              have hxy : ((a - 1 : ℕ) : ℝ) * s < (a : ℝ) * s := by rw [hcast]; nlinarith
              have hb := (Hfun_sub_bounds (((a - 1 : ℕ) : ℝ) * s) ((a : ℝ) * s) hx hxy).1
              have hdiff : (a : ℝ) * s - ((a - 1 : ℕ) : ℝ) * s = s := by rw [hcast]; ring
              rw [hdiff] at hb
              exact hb
          _ = Hfun (((M + 1 : ℕ) : ℝ) * s) - Hfun s := htel
      have hHneg : Hfun (((M + 1 : ℕ) : ℝ) * s) < 0 := Hfun_neg _ (by positivity)
      have hnegH : -Hfun s ≤ 1 + Real.log (1 + 1 / s) := by
        dsimp [Hfun]
        have hs1 : s / (Real.exp s - 1) ≤ 1 := by
          rw [div_le_one (by linarith [Real.add_one_le_exp s])]
          linarith [Real.add_one_le_exp s]
        linarith [neg_log_one_sub_exp_neg_le s hs]
      linarith
  rw [le_div_iff₀ (pow_pos hs 2), Finset.sum_mul]
  have heq : ∑ a ∈ Finset.Icc 1 M,
      (a : ℝ) * Real.exp ((a : ℝ) * s) / (Real.exp ((a : ℝ) * s) - 1) ^ 2 * s ^ 2 =
      ∑ a ∈ Finset.Icc 1 M,
        ((a : ℝ) * s * Real.exp ((a : ℝ) * s) / (Real.exp ((a : ℝ) * s) - 1) ^ 2) * s :=
    Finset.sum_congr rfl (fun a _ => by ring)
  rw [heq]
  exact hsum

lemma sum_mul_exp_div_sq_ge (K : ℕ) (s : ℝ) (hs : 0 < s) :
    (Real.log (1 / s) + Real.log (1 - Real.exp (-((K + 1 : ℕ) : ℝ) * s)) - 1) / s ^ 2 ≤
      ∑ a ∈ Finset.Icc 1 K, (a : ℝ) * Real.exp ((a : ℝ) * s) / (Real.exp ((a : ℝ) * s) - 1) ^ 2 := by
  have htel : ∑ a ∈ Finset.Icc 1 K,
      (Hfun (((a + 1 : ℕ) : ℝ) * s) - Hfun ((a : ℝ) * s)) =
      Hfun (((K + 1 : ℕ) : ℝ) * s) - Hfun s := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), ih]
      ring
  have hsum : Hfun (((K + 1 : ℕ) : ℝ) * s) - Hfun s ≤
      ∑ a ∈ Finset.Icc 1 K,
        ((a : ℝ) * s * Real.exp ((a : ℝ) * s) / (Real.exp ((a : ℝ) * s) - 1) ^ 2) * s := by
    rw [← htel]
    refine Finset.sum_le_sum (fun a ha => ?_)
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hx : 0 < (a : ℝ) * s := by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      nlinarith
    have hxy : (a : ℝ) * s < ((a + 1 : ℕ) : ℝ) * s := by push_cast; nlinarith
    have hb := (Hfun_sub_bounds ((a : ℝ) * s) (((a + 1 : ℕ) : ℝ) * s) hx hxy).2
    have hdiff : ((a + 1 : ℕ) : ℝ) * s - (a : ℝ) * s = s := by push_cast; ring
    rw [hdiff] at hb
    exact hb
  have hlb : Real.log (1 / s) + Real.log (1 - Real.exp (-((K + 1 : ℕ) : ℝ) * s)) - 1 ≤
      Hfun (((K + 1 : ℕ) : ℝ) * s) - Hfun s := by
    dsimp [Hfun]
    have h1 : 0 ≤ s / (Real.exp s - 1) := div_nonneg (le_of_lt hs) (by linarith [Real.add_one_le_exp s])
    have h2 : (((K + 1 : ℕ) : ℝ) * s) / (Real.exp (((K + 1 : ℕ) : ℝ) * s) - 1) ≤ 1 := by
      have hpos : 0 < ((K + 1 : ℕ) : ℝ) * s := by positivity
      rw [div_le_one (by linarith [Real.add_one_le_exp (((K + 1 : ℕ) : ℝ) * s)])]
      linarith [Real.add_one_le_exp (((K + 1 : ℕ) : ℝ) * s)]
    rw [neg_mul]
    linarith [neg_log_one_sub_exp_neg_ge s hs]
  rw [div_le_iff₀ (pow_pos hs 2), Finset.sum_mul]
  have heq : ∑ a ∈ Finset.Icc 1 K,
      (a : ℝ) * Real.exp ((a : ℝ) * s) / (Real.exp ((a : ℝ) * s) - 1) ^ 2 * s ^ 2 =
      ∑ a ∈ Finset.Icc 1 K,
        ((a : ℝ) * s * Real.exp ((a : ℝ) * s) / (Real.exp ((a : ℝ) * s) - 1) ^ 2) * s :=
    Finset.sum_congr rfl (fun a _ => by ring)
  rw [heq]
  exact le_trans hlb hsum

/-! #### Divisor summatory identities and bounds -/

lemma sum_divisors_eq_hyperbola (N : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 N, ((Nat.divisors m).card : ℝ) * f m =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), f (a * b) := by
  have h1 : ∀ m ∈ Finset.Icc 1 N,
      ((Nat.divisors m).card : ℝ) * f m = ∑ a ∈ Nat.divisors m, f m := by
    intro m _; rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_sigma']
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨m, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hm1, hmN⟩, ⟨ham, hm0⟩⟩
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos ham (by omega)
    have haN : a ≤ N := le_trans (Nat.le_of_dvd (by omega) ham) hmN
    have hb1 : 1 ≤ m / a := Nat.div_pos (Nat.le_of_dvd (by omega) ham) ha1
    have hbN : m / a ≤ N / a := Nat.div_le_div_right hmN
    exact ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
  · intro ⟨m1, a1⟩ hp1 ⟨m2, a2⟩ hp2 heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hdiv⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp1 hp2
    have hm1 : a1 * (m1 / a1) = m1 := Nat.mul_div_cancel' hp1.2.1
    have hm2 : a1 * (m2 / a1) = m2 := Nat.mul_div_cancel' hp2.2.1
    have hmeq : m1 = m2 := by rw [← hm1, ← hm2, hdiv]
    subst hmeq; rfl
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
    have hab1 : 1 ≤ a * b := Nat.mul_pos ha1 hb1
    have habN : a * b ≤ N := by
      calc a * b ≤ a * (N / a) := Nat.mul_le_mul_left a hbN
        _ ≤ N := Nat.mul_div_le N a
    refine ⟨⟨a * b, a⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨hab1, habN⟩, dvd_mul_right a b, by omega⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq]
      exact ⟨trivial, Nat.mul_div_cancel_left b ha1⟩
  · intro ⟨m, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
    rw [Nat.mul_div_cancel' hp.2.1]

lemma geom_sum_Icc (q : ℝ) (hq : q ≠ 1) (B : ℕ) :
    ∑ b ∈ Finset.Icc 1 B, q ^ b = q * (1 - q ^ B) / (1 - q) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [show Finset.Icc 1 (B + 1) = insert (B + 1) (Finset.Icc 1 B) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), ih]
    have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    field_simp [hne]
    rw [pow_succ]; ring

lemma weighted_geom_sum_Icc (q : ℝ) (hq : q ≠ 1) (B : ℕ) :
    ∑ b ∈ Finset.Icc 1 B, (b : ℝ) * q ^ b =
      q * (1 - q ^ B - (B : ℝ) * (1 - q) * q ^ B) / (1 - q) ^ 2 := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [show Finset.Icc 1 (B + 1) = insert (B + 1) (Finset.Icc 1 B) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), ih]
    have hne : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    field_simp [hne]
    push_cast
    rw [pow_succ]
    ring

lemma sum_divisors_exp_le (N : ℕ) (s : ℝ) (hs : 0 < s) :
    ∑ m ∈ Finset.Icc 1 N, ((Nat.divisors m).card : ℝ) * Real.exp (-(m : ℝ) * s) ≤
      (1 + Real.log (1 + 1 / s)) / s := by
  rw [sum_divisors_eq_hyperbola]
  have h1 : ∀ a ∈ Finset.Icc 1 N,
      ∑ b ∈ Finset.Icc 1 (N / a), Real.exp (-((a * b : ℕ) : ℝ) * s) ≤
        1 / (Real.exp ((a : ℝ) * s) - 1) := by
    intro a ha
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    set q := Real.exp (-((a : ℝ) * s))
    have hq0 : 0 < q := Real.exp_pos _
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hpow : ∀ b : ℕ, Real.exp (-((a * b : ℕ) : ℝ) * s) = q ^ b := by
      intro b; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hpow]
    rw [geom_sum_Icc q (ne_of_lt hq1)]
    have hle : q * (1 - q ^ (N / a)) / (1 - q) ≤ q / (1 - q) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      have : 0 ≤ q ^ (N / a) := pow_nonneg (le_of_lt hq0) _
      nlinarith
    have heq : q / (1 - q) = 1 / (Real.exp ((a : ℝ) * s) - 1) := by
      have hne1 : 1 - q ≠ 0 := by linarith
      have hne2 : Real.exp ((a : ℝ) * s) - 1 ≠ 0 := by
        have : 1 < Real.exp ((a : ℝ) * s) := Real.one_lt_exp_iff.mpr (by nlinarith)
        linarith
      have hmul : q * (Real.exp ((a : ℝ) * s) - 1) = 1 - q := by
        dsimp [q]; rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      field_simp [hne1, hne2]
      linarith
    linarith
  exact le_trans (Finset.sum_le_sum h1) (sum_inv_exp_sub_one_le N s hs)

lemma sum_divisors_exp_ge (M : ℕ) (hM : 2 ≤ M) (s : ℝ) (hs : 0 < s) :
    (1 - Real.exp (-((M : ℝ) / 2) * s)) *
        ((Real.log (1 / s) + Real.log (1 - Real.exp (-((M : ℝ) / 2) * s))) / s) ≤
      ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * Real.exp (-(m : ℝ) * s) := by
  rw [sum_divisors_eq_hyperbola]
  set K := M / 2
  have hsub : Finset.Icc 1 K ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_right (Nat.div_le_self M 2)
  have h1 : ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 (M / a), Real.exp (-((a * b : ℕ) : ℝ) * s) ≤
      ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 (M / a), Real.exp (-((a * b : ℕ) : ℝ) * s) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)))
  have h2 : ∀ a ∈ Finset.Icc 1 K,
      (1 - Real.exp (-((M : ℝ) / 2) * s)) * (1 / (Real.exp ((a : ℝ) * s) - 1)) ≤
        ∑ b ∈ Finset.Icc 1 (M / a), Real.exp (-((a * b : ℕ) : ℝ) * s) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haK : a ≤ K := (Finset.mem_Icc.mp ha).2
    have ha1r : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    set q := Real.exp (-((a : ℝ) * s))
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hpow : ∀ b : ℕ, Real.exp (-((a * b : ℕ) : ℝ) * s) = q ^ b := by
      intro b; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hpow]
    rw [geom_sum_Icc q (ne_of_lt hq1)]
    have heq : q / (1 - q) = 1 / (Real.exp ((a : ℝ) * s) - 1) := by
      have hne1 : 1 - q ≠ 0 := by linarith
      have hne2 : Real.exp ((a : ℝ) * s) - 1 ≠ 0 := by
        have : 1 < Real.exp ((a : ℝ) * s) := Real.one_lt_exp_iff.mpr (by nlinarith)
        linarith
      have hmul : q * (Real.exp ((a : ℝ) * s) - 1) = 1 - q := by
        dsimp [q]; rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      field_simp [hne1, hne2]; linarith
    have hab : (M : ℝ) / 2 ≤ ((a * (M / a) : ℕ) : ℝ) := by
      have hnat : M ≤ 2 * (a * (M / a)) := by
        have hdm := Nat.div_add_mod M a
        have hmod : M % a < a := Nat.mod_lt M ha1
        have h2a : 2 * a ≤ M := by omega
        omega
      have : (M : ℝ) ≤ 2 * ((a * (M / a) : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hqB : q ^ (M / a) ≤ Real.exp (-((M : ℝ) / 2) * s) := by
      dsimp [q]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have : ((M / a : ℕ) : ℝ) * -((a : ℝ) * s) = -(((a * (M / a) : ℕ) : ℝ) * s) := by push_cast; ring
      rw [this]
      nlinarith
    have hpos : 0 ≤ q / (1 - q) := div_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
    calc (1 - Real.exp (-((M : ℝ) / 2) * s)) * (1 / (Real.exp ((a : ℝ) * s) - 1))
        = (1 - Real.exp (-((M : ℝ) / 2) * s)) * (q / (1 - q)) := by rw [heq]
      _ ≤ (1 - q ^ (M / a)) * (q / (1 - q)) := mul_le_mul_of_nonneg_right (by linarith) hpos
      _ = q * (1 - q ^ (M / a)) / (1 - q) := by ring
  have hK1 : (M : ℝ) / 2 ≤ ((K + 1 : ℕ) : ℝ) := by
    have : M ≤ 2 * (K + 1) := by omega
    have : (M : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hlogK : Real.log (1 - Real.exp (-((M : ℝ) / 2) * s)) ≤
      Real.log (1 - Real.exp (-((K + 1 : ℕ) : ℝ) * s)) := by
    apply Real.log_le_log
    · have : Real.exp (-((M : ℝ) / 2) * s) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      linarith
    · have : Real.exp (-((K + 1 : ℕ) : ℝ) * s) ≤ Real.exp (-((M : ℝ) / 2) * s) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
  have hfac0 : 0 ≤ 1 - Real.exp (-((M : ℝ) / 2) * s) := by
    have : Real.exp (-((M : ℝ) / 2) * s) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  calc (1 - Real.exp (-((M : ℝ) / 2) * s)) *
          ((Real.log (1 / s) + Real.log (1 - Real.exp (-((M : ℝ) / 2) * s))) / s)
      ≤ (1 - Real.exp (-((M : ℝ) / 2) * s)) *
          ((Real.log (1 / s) + Real.log (1 - Real.exp (-((K + 1 : ℕ) : ℝ) * s))) / s) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (le_of_lt hs)) hfac0
    _ ≤ (1 - Real.exp (-((M : ℝ) / 2) * s)) *
          ∑ a ∈ Finset.Icc 1 K, 1 / (Real.exp ((a : ℝ) * s) - 1) :=
        mul_le_mul_of_nonneg_left (sum_inv_exp_sub_one_ge K s hs) hfac0
    _ = ∑ a ∈ Finset.Icc 1 K,
          (1 - Real.exp (-((M : ℝ) / 2) * s)) * (1 / (Real.exp ((a : ℝ) * s) - 1)) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 (M / a), Real.exp (-((a * b : ℕ) : ℝ) * s) :=
        Finset.sum_le_sum h2
    _ ≤ _ := h1

lemma sum_mul_divisors_exp_le (M : ℕ) (s : ℝ) (hs : 0 < s) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((Nat.divisors m).card : ℝ) * Real.exp (-(m : ℝ) * s) ≤
      (2 + Real.log (1 + 1 / s)) / s ^ 2 := by
  have hrew : ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((Nat.divisors m).card : ℝ) * Real.exp (-(m : ℝ) * s) =
      ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * ((m : ℝ) * Real.exp (-(m : ℝ) * s)) :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hrew, sum_divisors_eq_hyperbola]
  have h1 : ∀ a ∈ Finset.Icc 1 M,
      ∑ b ∈ Finset.Icc 1 (M / a), ((a * b : ℕ) : ℝ) * Real.exp (-((a * b : ℕ) : ℝ) * s) ≤
        (a : ℝ) * Real.exp ((a : ℝ) * s) / (Real.exp ((a : ℝ) * s) - 1) ^ 2 := by
    intro a ha
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    set q := Real.exp (-((a : ℝ) * s))
    have hq0 : 0 < q := Real.exp_pos _
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hterm : ∀ b : ℕ,
        ((a * b : ℕ) : ℝ) * Real.exp (-((a * b : ℕ) : ℝ) * s) = (a : ℝ) * ((b : ℝ) * q ^ b) := by
      intro b; dsimp [q]; rw [← Real.exp_nat_mul]; push_cast
      rw [show (b : ℝ) * -((a : ℝ) * s) = -((a : ℝ) * (b : ℝ)) * s by ring]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [weighted_geom_sum_Icc q (ne_of_lt hq1)]
    have hnum : 1 - q ^ (M / a) - ((M / a : ℕ) : ℝ) * (1 - q) * q ^ (M / a) ≤ 1 := by
      have h1 : 0 ≤ q ^ (M / a) := pow_nonneg (le_of_lt hq0) _
      have h2 : 0 ≤ ((M / a : ℕ) : ℝ) * (1 - q) * q ^ (M / a) := by positivity
      linarith
    have hle : q * (1 - q ^ (M / a) - ((M / a : ℕ) : ℝ) * (1 - q) * q ^ (M / a)) / (1 - q) ^ 2 ≤
        q / (1 - q) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    have heq : q / (1 - q) ^ 2 = Real.exp ((a : ℝ) * s) / (Real.exp ((a : ℝ) * s) - 1) ^ 2 := by
      have hne1 : 1 - q ≠ 0 := by linarith
      have hne2 : Real.exp ((a : ℝ) * s) - 1 ≠ 0 := by
        have : 1 < Real.exp ((a : ℝ) * s) := Real.one_lt_exp_iff.mpr (by nlinarith)
        linarith
      have hmul : q * (Real.exp ((a : ℝ) * s) - 1) = 1 - q := by
        dsimp [q]; rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hmul2 : q * Real.exp ((a : ℝ) * s) = 1 := by
        dsimp [q]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      field_simp [hne1, hne2]
      calc q * (Real.exp ((a : ℝ) * s) - 1) ^ 2
          = (q * Real.exp ((a : ℝ) * s)) * q * (Real.exp ((a : ℝ) * s) - 1) ^ 2 := by rw [hmul2, one_mul]
        _ = Real.exp ((a : ℝ) * s) * (q * (Real.exp ((a : ℝ) * s) - 1)) ^ 2 := by ring
        _ = Real.exp ((a : ℝ) * s) * (1 - q) ^ 2 := by rw [hmul]
        _ = (1 - q) ^ 2 * Real.exp ((a : ℝ) * s) := by ring
    calc (a : ℝ) * (q * (1 - q ^ (M / a) - ((M / a : ℕ) : ℝ) * (1 - q) * q ^ (M / a)) / (1 - q) ^ 2)
        ≤ (a : ℝ) * (q / (1 - q) ^ 2) := mul_le_mul_of_nonneg_left hle (by linarith)
      _ = (a : ℝ) * Real.exp ((a : ℝ) * s) / (Real.exp ((a : ℝ) * s) - 1) ^ 2 := by rw [heq]; ring
  exact le_trans (Finset.sum_le_sum h1) (sum_mul_exp_div_sq_le M s hs)

lemma sum_mul_divisors_exp_ge (M : ℕ) (hM : 2 ≤ M) (s : ℝ) (hs : 0 < s) (hMs : 12 ≤ (M : ℝ) * s) :
    (1 - 6 / ((M : ℝ) * s)) *
        ((Real.log (1 / s) + Real.log (1 - Real.exp (-((M : ℝ) / 2) * s)) - 1) / s ^ 2) ≤
      ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((Nat.divisors m).card : ℝ) * Real.exp (-(m : ℝ) * s) := by
  have hrew : ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((Nat.divisors m).card : ℝ) * Real.exp (-(m : ℝ) * s) =
      ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * ((m : ℝ) * Real.exp (-(m : ℝ) * s)) :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hrew, sum_divisors_eq_hyperbola]
  set K := M / 2
  have hsub : Finset.Icc 1 K ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_right (Nat.div_le_self M 2)
  have h1 : ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 (M / a),
        ((a * b : ℕ) : ℝ) * Real.exp (-((a * b : ℕ) : ℝ) * s) ≤
      ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 (M / a),
        ((a * b : ℕ) : ℝ) * Real.exp (-((a * b : ℕ) : ℝ) * s) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  have h2 : ∀ a ∈ Finset.Icc 1 K,
      (1 - 6 / ((M : ℝ) * s)) *
          ((a : ℝ) * Real.exp ((a : ℝ) * s) / (Real.exp ((a : ℝ) * s) - 1) ^ 2) ≤
        ∑ b ∈ Finset.Icc 1 (M / a), ((a * b : ℕ) : ℝ) * Real.exp (-((a * b : ℕ) : ℝ) * s) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haK : a ≤ K := (Finset.mem_Icc.mp ha).2
    have ha1r : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    set q := Real.exp (-((a : ℝ) * s))
    have hq0 : 0 < q := Real.exp_pos _
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hterm : ∀ b : ℕ,
        ((a * b : ℕ) : ℝ) * Real.exp (-((a * b : ℕ) : ℝ) * s) = (a : ℝ) * ((b : ℝ) * q ^ b) := by
      intro b; dsimp [q]; rw [← Real.exp_nat_mul]; push_cast
      rw [show (b : ℝ) * -((a : ℝ) * s) = -((a : ℝ) * (b : ℝ)) * s by ring]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [weighted_geom_sum_Icc q (ne_of_lt hq1)]
    have heq : q / (1 - q) ^ 2 = Real.exp ((a : ℝ) * s) / (Real.exp ((a : ℝ) * s) - 1) ^ 2 := by
      have hne1 : 1 - q ≠ 0 := by linarith
      have hne2 : Real.exp ((a : ℝ) * s) - 1 ≠ 0 := by
        have : 1 < Real.exp ((a : ℝ) * s) := Real.one_lt_exp_iff.mpr (by nlinarith)
        linarith
      have hmul : q * (Real.exp ((a : ℝ) * s) - 1) = 1 - q := by
        dsimp [q]; rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hmul2 : q * Real.exp ((a : ℝ) * s) = 1 := by
        dsimp [q]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      field_simp [hne1, hne2]
      calc q * (Real.exp ((a : ℝ) * s) - 1) ^ 2
          = (q * Real.exp ((a : ℝ) * s)) * q * (Real.exp ((a : ℝ) * s) - 1) ^ 2 := by rw [hmul2, one_mul]
        _ = Real.exp ((a : ℝ) * s) * (q * (Real.exp ((a : ℝ) * s) - 1)) ^ 2 := by ring
        _ = Real.exp ((a : ℝ) * s) * (1 - q) ^ 2 := by rw [hmul]
        _ = (1 - q) ^ 2 * Real.exp ((a : ℝ) * s) := by ring
    set u := ((a * (M / a) : ℕ) : ℝ) * s
    have hu_ge : (M : ℝ) * s / 2 ≤ u := by
      have hnat : M ≤ 2 * (a * (M / a)) := by
        have hdm := Nat.div_add_mod M a
        have hmod : M % a < a := Nat.mod_lt M ha1
        have h2a : 2 * a ≤ M := by omega
        omega
      have : (M : ℝ) ≤ 2 * ((a * (M / a) : ℕ) : ℝ) := by exact_mod_cast hnat
      dsimp [u]; nlinarith
    have hu_pos : 0 < u := by linarith
    have hqB_eq : q ^ (M / a) = Real.exp (-u) := by
      dsimp [q, u]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hexp1 : Real.exp (-u) ≤ 1 / u := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ hu_pos (by linarith [Real.add_one_le_exp u])
    have hexp2 : u * Real.exp (-u) ≤ 2 / u := by
      have hsq : u ^ 2 / 2 ≤ Real.exp u := by
        have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hu_pos) 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      rw [Real.exp_neg, le_div_iff₀ hu_pos]
      have hinv : (Real.exp u)⁻¹ ≤ (u ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hsq
      have hcalc : u * (Real.exp u)⁻¹ * u ≤ u * (u ^ 2 / 2)⁻¹ * u := by
        gcongr
      have heq2 : u * (u ^ 2 / 2)⁻¹ * u = 2 := by field_simp [ne_of_gt hu_pos]
      linarith
    have h1q : 1 - q ≤ (a : ℝ) * s := by
      dsimp [q]; linarith [Real.add_one_le_exp (-((a : ℝ) * s))]
    have hterm2 : ((M / a : ℕ) : ℝ) * (1 - q) * q ^ (M / a) ≤ 2 / u := by
      calc ((M / a : ℕ) : ℝ) * (1 - q) * q ^ (M / a)
          ≤ ((M / a : ℕ) : ℝ) * ((a : ℝ) * s) * Real.exp (-u) := by
            rw [hqB_eq]
            gcongr
        _ = u * Real.exp (-u) := by dsimp [u]; push_cast; ring
        _ ≤ 2 / u := hexp2
    have htail : 1 - 6 / ((M : ℝ) * s) ≤
        1 - q ^ (M / a) - ((M / a : ℕ) : ℝ) * (1 - q) * q ^ (M / a) := by
      have h3u : 3 / u ≤ 6 / ((M : ℝ) * s) := by
        have : 6 / ((M : ℝ) * s) = 3 / ((M : ℝ) * s / 2) := by ring
        rw [this]
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hu_ge
      rw [hqB_eq] at hterm2 ⊢
      linarith [show (1 : ℝ) / u + 2 / u = 3 / u by ring]
    have hfac_pos : 0 ≤ (a : ℝ) * (q / (1 - q) ^ 2) := by positivity
    calc (1 - 6 / ((M : ℝ) * s)) *
            ((a : ℝ) * Real.exp ((a : ℝ) * s) / (Real.exp ((a : ℝ) * s) - 1) ^ 2)
        = (1 - 6 / ((M : ℝ) * s)) * ((a : ℝ) * (q / (1 - q) ^ 2)) := by rw [heq]; ring
      _ ≤ (1 - q ^ (M / a) - ((M / a : ℕ) : ℝ) * (1 - q) * q ^ (M / a)) *
            ((a : ℝ) * (q / (1 - q) ^ 2)) :=
          mul_le_mul_of_nonneg_right htail hfac_pos
      _ = (a : ℝ) * (q * (1 - q ^ (M / a) - ((M / a : ℕ) : ℝ) * (1 - q) * q ^ (M / a)) / (1 - q) ^ 2) := by ring
  have hK1 : (M : ℝ) / 2 ≤ ((K + 1 : ℕ) : ℝ) := by
    have : M ≤ 2 * (K + 1) := by omega
    have : (M : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hlogK : Real.log (1 - Real.exp (-((M : ℝ) / 2) * s)) ≤
      Real.log (1 - Real.exp (-((K + 1 : ℕ) : ℝ) * s)) := by
    apply Real.log_le_log
    · have : Real.exp (-((M : ℝ) / 2) * s) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    · have : Real.exp (-((K + 1 : ℕ) : ℝ) * s) ≤ Real.exp (-((M : ℝ) / 2) * s) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
  have hfac0 : 0 ≤ 1 - 6 / ((M : ℝ) * s) := by
    have : 6 / ((M : ℝ) * s) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  calc (1 - 6 / ((M : ℝ) * s)) *
          ((Real.log (1 / s) + Real.log (1 - Real.exp (-((M : ℝ) / 2) * s)) - 1) / s ^ 2)
      ≤ (1 - 6 / ((M : ℝ) * s)) *
          ((Real.log (1 / s) + Real.log (1 - Real.exp (-((K + 1 : ℕ) : ℝ) * s)) - 1) / s ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (sq_nonneg s)) hfac0
    _ ≤ (1 - 6 / ((M : ℝ) * s)) *
          ∑ a ∈ Finset.Icc 1 K, (a : ℝ) * Real.exp ((a : ℝ) * s) / (Real.exp ((a : ℝ) * s) - 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_mul_exp_div_sq_ge K s hs) hfac0
    _ = ∑ a ∈ Finset.Icc 1 K,
          (1 - 6 / ((M : ℝ) * s)) *
            ((a : ℝ) * Real.exp ((a : ℝ) * s) / (Real.exp ((a : ℝ) * s) - 1) ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 (M / a),
          ((a * b : ℕ) : ℝ) * Real.exp (-((a * b : ℕ) : ℝ) * s) :=
        Finset.sum_le_sum h2
    _ ≤ _ := h1

lemma sum_inv_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ M ih =>
    cases M with
    | zero => simp
    | succ M =>
      rw [show Finset.Icc 1 (M + 2) = insert (M + 2) (Finset.Icc 1 (M + 1)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      have hih := ih (by omega)
      have hpos1 : (0 : ℝ) < (M + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (M + 2 : ℕ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
      rw [Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2)] at hlog
      have hdiff : ((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ) - 1 = -(1 : ℝ) / ((M + 2 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hpos2]; push_cast; ring
      have hM2 : ((M + 1 + 1 : ℕ) : ℝ) = ((M + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hM2]
      linarith [show -(1 : ℝ) / ((M + 2 : ℕ) : ℝ) = -(1 / ((M + 2 : ℕ) : ℝ)) by ring]

lemma sum_divisors_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) := by
  have h1 : ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) =
      ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * (1 : ℝ) := by simp
  rw [h1, sum_divisors_eq_hyperbola]
  calc ∑ a ∈ Finset.Icc 1 M, ∑ _b ∈ Finset.Icc 1 (M / a), (1 : ℝ)
      = ∑ a ∈ Finset.Icc 1 M, ((M / a : ℕ) : ℝ) := by simp
    _ ≤ ∑ a ∈ Finset.Icc 1 M, (M : ℝ) * (1 / (a : ℝ)) := by
        refine Finset.sum_le_sum (fun a ha => ?_)
        have ha1 : (0 : ℝ) < a := by exact_mod_cast (Finset.mem_Icc.mp ha).1
        rw [mul_one_div, le_div_iff₀ ha1]
        have : (M / a) * a ≤ M := Nat.div_mul_le_self M a
        exact_mod_cast this
    _ = (M : ℝ) * ∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_le M hM) (Nat.cast_nonneg M)

lemma sum_divisors_div_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) / (m : ℝ) ≤ (1 + Real.log (M : ℝ)) ^ 2 := by
  have h1 : ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) / (m : ℝ) =
      ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * (1 / (m : ℝ)) := by
    refine Finset.sum_congr rfl (fun _ _ => by ring)
  rw [h1, sum_divisors_eq_hyperbola]
  calc ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 (M / a), (1 : ℝ) / ((a * b : ℕ) : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / ((a : ℝ) * (b : ℝ)) := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        have hsub : Finset.Icc 1 (M / a) ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_right (Nat.div_le_self M a)
        calc ∑ b ∈ Finset.Icc 1 (M / a), (1 : ℝ) / ((a * b : ℕ) : ℝ)
            = ∑ b ∈ Finset.Icc 1 (M / a), (1 : ℝ) / ((a : ℝ) * (b : ℝ)) := by
              refine Finset.sum_congr rfl (fun _ _ => by push_cast; rfl)
          _ ≤ ∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / ((a : ℝ) * (b : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ)) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => by ring)
    _ ≤ (1 + Real.log (M : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) (sum_inv_le M hM) 2

/-! ### Section 3: Power Series Combinatorics (Upper and Lower Bounds on `a n`) -/

def NonnegCoeff (F : PowerSeries ℚ) : Prop :=
  ∀ k : ℕ, 0 ≤ PowerSeries.coeff k F

lemma nonnegCoeff_one : NonnegCoeff (1 : PowerSeries ℚ) := by
  intro k
  rw [PowerSeries.coeff_one]
  split_ifs <;> norm_num

lemma nonnegCoeff_X_pow (m : ℕ) : NonnegCoeff ((PowerSeries.X : PowerSeries ℚ) ^ m) := by
  intro k
  rw [PowerSeries.coeff_X_pow]
  split_ifs <;> norm_num

lemma nonnegCoeff_add {F G : PowerSeries ℚ} (hF : NonnegCoeff F) (hG : NonnegCoeff G) :
    NonnegCoeff (F + G) := by
  intro k
  rw [map_add]
  exact add_nonneg (hF k) (hG k)

lemma nonnegCoeff_mul {F G : PowerSeries ℚ} (hF : NonnegCoeff F) (hG : NonnegCoeff G) :
    NonnegCoeff (F * G) := by
  intro k
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg (fun p _ => mul_nonneg (hF p.1) (hG p.2))

lemma nonnegCoeff_pow {F : PowerSeries ℚ} (hF : NonnegCoeff F) (e : ℕ) :
    NonnegCoeff (F ^ e) := by
  induction e with
  | zero => simpa using nonnegCoeff_one
  | succ e ih => rw [pow_succ]; exact nonnegCoeff_mul ih hF

lemma nonnegCoeff_prod {ι : Type*} (S : Finset ι) (F : ι → PowerSeries ℚ)
    (hF : ∀ i ∈ S, NonnegCoeff (F i)) : NonnegCoeff (∏ i ∈ S, F i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using nonnegCoeff_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact nonnegCoeff_mul (hF a (Finset.mem_insert_self a s))
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

noncomputable def geomSeries (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun k => if m ∣ k then 1 else 0)

lemma nonnegCoeff_geomSeries (m : ℕ) : NonnegCoeff (geomSeries m) := by
  intro k
  simp only [geomSeries, PowerSeries.coeff_mk]
  split_ifs <;> norm_num

lemma coeff_X_pow_mul (m k : ℕ) (g : PowerSeries ℚ) :
    PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℚ) ^ m * g) =
      if m ≤ k then PowerSeries.coeff (k - m) g else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases hmk : m ≤ k
  · rw [if_pos hmk]
    rw [Finset.sum_eq_single (m, k - m)]
    · simp [PowerSeries.coeff_X_pow]
    · intro p hp hne
      have hp1 : p.1 ≠ m := by
        intro heq
        apply hne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        ext <;> omega
      simp [PowerSeries.coeff_X_pow, hp1]
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
  · rw [if_neg hmk]
    refine Finset.sum_eq_zero (fun p hp => ?_)
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp1 : p.1 ≠ m := by omega
    simp [PowerSeries.coeff_X_pow, hp1]

lemma one_sub_X_pow_mul_geomSeries (m : ℕ) (hm : 1 ≤ m) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) * geomSeries m = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul, PowerSeries.coeff_one]
  simp only [geomSeries, PowerSeries.coeff_mk]
  by_cases hmk : m ≤ k
  · rw [if_pos hmk]
    have hk0 : k ≠ 0 := by omega
    rw [if_neg hk0]
    have hdvd : m ∣ k ↔ m ∣ (k - m) := by
      constructor
      · intro ⟨c, hc⟩
        refine ⟨c - 1, ?_⟩
        rw [Nat.mul_sub_left_distrib, mul_one, ← hc]
      · intro ⟨c, hc⟩
        refine ⟨c + 1, ?_⟩
        rw [mul_add, mul_one, ← hc, Nat.sub_add_cancel hmk]
    by_cases h : m ∣ k
    · rw [if_pos h, if_pos (hdvd.mp h), sub_self]
    · rw [if_neg h, if_neg (mt hdvd.mpr h), sub_self]
  · rw [if_neg hmk, sub_zero]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [if_neg hk0]
      have hndvd : ¬ m ∣ k := by
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      rw [if_neg hndvd]

lemma inv_one_sub_X_pow (m : ℕ) (hm : 1 ≤ m) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹ = geomSeries m := by
  have hcc : PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) = 1 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
  have hmul_inv : (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) *
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    rw [hcc]
    exact one_ne_zero
  calc (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹
      = 1 * (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹ := (one_mul _).symm
    _ = (geomSeries m * (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)) *
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹ := by
        rw [mul_comm (geomSeries m), one_sub_X_pow_mul_geomSeries m hm]
    _ = geomSeries m * ((1 - (PowerSeries.X : PowerSeries ℚ) ^ m) *
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹) := by ring
    _ = geomSeries m * 1 := by rw [hmul_inv]
    _ = geomSeries m := mul_one _

lemma hockey_stick (e r : ℕ) :
    ∑ s ∈ Finset.range (r + 1), Nat.choose (e + s) s = Nat.choose (e + 1 + r) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : e + 1 + (r + 1) = (e + r + 1) + 1 := by omega
    have h2 : e + 1 + r = e + r + 1 := by omega
    have h3 : e + (r + 1) = e + r + 1 := by omega
    rw [h1, h2, h3, Nat.choose_succ_succ (e + r + 1) r]

lemma coeff_geomSeries_pow_clean (m e k : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff k ((geomSeries m) ^ (e + 1)) =
      if m ∣ k then (Nat.choose (e + k / m) (k / m) : ℚ) else 0 := by
  induction e generalizing k with
  | zero =>
    simp only [zero_add, pow_one, geomSeries, PowerSeries.coeff_mk, Nat.choose_self, Nat.cast_one]
  | succ e ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    by_cases hmk : m ∣ k
    · rw [if_pos hmk]
      rcases hmk with ⟨r, rfl⟩
      have hdiv : m * r / m = r := Nat.mul_div_cancel_left r hm
      rw [hdiv]
      have hsum_eq : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m * r),
          PowerSeries.coeff p.1 ((geomSeries m) ^ (e + 1)) * PowerSeries.coeff p.2 (geomSeries m) =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (m * r)).filter (fun p => m ∣ p.1),
            PowerSeries.coeff p.1 ((geomSeries m) ^ (e + 1)) * PowerSeries.coeff p.2 (geomSeries m) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun p hp hnot => ?_)
        have hnd : ¬ m ∣ p.1 := by simpa [Finset.mem_filter, hp] using hnot
        rw [ih p.1, if_neg hnd, zero_mul]
      rw [hsum_eq]
      have hbij : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (m * r)).filter (fun p => m ∣ p.1),
            PowerSeries.coeff p.1 ((geomSeries m) ^ (e + 1)) * PowerSeries.coeff p.2 (geomSeries m) =
          ∑ s ∈ Finset.range (r + 1), (Nat.choose (e + s) s : ℚ) := by
        symm
        refine Finset.sum_bij (fun s _ => (m * s, m * (r - s))) ?_ ?_ ?_ ?_
        · intro s hs
          rw [Finset.mem_range] at hs
          rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
          exact ⟨by dsimp only; rw [← mul_add, show s + (r - s) = r by omega], dvd_mul_right m s⟩
        · intro s1 _ s2 _ heq
          have : m * s1 = m * s2 := congrArg Prod.fst heq
          exact Nat.eq_of_mul_eq_mul_left hm this
        · intro p hp
          rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
          rcases hp with ⟨hsum, ⟨s, hs⟩⟩
          have hsr : s ≤ r := by
            have : m * s ≤ m * r := by omega
            exact Nat.le_of_mul_le_mul_left this hm
          refine ⟨s, Finset.mem_range.mpr (by omega), ?_⟩
          ext
          · exact hs.symm
          · have : m * (r - s) = m * r - m * s := Nat.mul_sub_left_distrib m r s
            omega
        · intro s hs
          rw [ih (m * s), if_pos (dvd_mul_right m s), Nat.mul_div_cancel_left s hm]
          simp only [geomSeries, PowerSeries.coeff_mk, dvd_mul_right, ↓reduceIte, mul_one]
      rw [hbij]
      exact_mod_cast hockey_stick e r
    · rw [if_neg hmk]
      refine Finset.sum_eq_zero (fun p hp => ?_)
      rw [ih p.1]
      simp only [geomSeries, PowerSeries.coeff_mk]
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases h1 : m ∣ p.1
      · have h2 : ¬ m ∣ p.2 := by
          intro h2
          apply hmk
          rw [← hsum]
          exact dvd_add h1 h2
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]

lemma coeff_one_add_X_pow_pow_clean (m e k : ℕ) (hm : 1 ≤ m) (hk : k ≤ e) :
    PowerSeries.coeff (m * k) ((1 + (PowerSeries.X : PowerSeries ℚ) ^ m) ^ e) =
      (Nat.choose e k : ℚ) := by
  rw [add_comm, add_pow]
  rw [map_sum]
  rw [Finset.sum_eq_single k]
  · simp only [one_pow, mul_one, ← pow_mul]
    rw [mul_comm ((PowerSeries.X : PowerSeries ℚ) ^ _), ← nsmul_eq_mul, map_nsmul,
      PowerSeries.coeff_X_pow, if_pos rfl, nsmul_eq_mul, mul_one]
  · intro j _ hjk
    simp only [one_pow, mul_one, ← pow_mul]
    rw [mul_comm ((PowerSeries.X : PowerSeries ℚ) ^ _), ← nsmul_eq_mul, map_nsmul,
      PowerSeries.coeff_X_pow]
    have hne : m * k ≠ m * j := fun h => hjk (Nat.eq_of_mul_eq_mul_left hm h).symm
    rw [if_neg hne, smul_zero]
  · intro hmem
    exfalso; exact hmem (Finset.mem_range.mpr (by omega))

lemma coeff_zero_one_add_X_pow (m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff 0 (1 + (PowerSeries.X : PowerSeries ℚ) ^ m) = 1 := by
  rw [map_add, PowerSeries.coeff_one, if_pos rfl, PowerSeries.coeff_X_pow, if_neg (by omega), add_zero]

lemma coeff_zero_geomSeries (m : ℕ) :
    PowerSeries.coeff 0 (geomSeries m) = 1 := by
  simp [geomSeries]

lemma coeff_zero_pow_one {F : PowerSeries ℚ} (hF : PowerSeries.coeff 0 F = 1) (e : ℕ) :
    PowerSeries.coeff 0 (F ^ e) = 1 := by
  induction e with
  | zero => simp [PowerSeries.coeff_one]
  | succ e ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    simp [ih, hF]

/-! #### Truncated evaluation for the upper bound -/

noncomputable def evalTrunc (n : ℕ) (x : ℝ) (F : PowerSeries ℚ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((PowerSeries.coeff k F : ℚ) : ℝ) * x ^ k

lemma evalTrunc_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) {F : PowerSeries ℚ} (hF : NonnegCoeff F) :
    0 ≤ evalTrunc n x F := by
  refine Finset.sum_nonneg (fun k _ => mul_nonneg (Rat.cast_nonneg.mpr (hF k)) (pow_nonneg hx k))

lemma evalTrunc_mul_le_clean (n : ℕ) {x : ℝ} (hx : 0 ≤ x) {F G : PowerSeries ℚ}
    (hF : NonnegCoeff F) (hG : NonnegCoeff G) :
    evalTrunc n x (F * G) ≤ evalTrunc n x F * evalTrunc n x G := by
  unfold evalTrunc
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range (n + 1), ((PowerSeries.coeff k (F * G) : ℚ) : ℝ) * x ^ k =
      ∑ k ∈ Finset.range (n + 1),
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          (((PowerSeries.coeff p.1 F : ℚ) : ℝ) * x ^ p.1) * (((PowerSeries.coeff p.2 G : ℚ) : ℝ) * x ^ p.2) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [Rat.cast_mul, ← hsum, pow_add]
    ring
  rw [h1, Finset.sum_sigma']
  have h2 : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        ((PowerSeries.coeff i F : ℚ) : ℝ) * x ^ i * (((PowerSeries.coeff j G : ℚ) : ℝ) * x ^ j) =
      ∑ p ∈ (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)),
        (((PowerSeries.coeff p.1 F : ℚ) : ℝ) * x ^ p.1) * (((PowerSeries.coeff p.2 G : ℚ) : ℝ) * x ^ p.2) := by
    rw [Finset.sum_product]
  rw [h2]
  let f : (k : ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun q => q.2
  have hinj : Set.InjOn f ((Finset.range (n + 1)).sigma Finset.HasAntidiagonal.antidiagonal : Set _) := by
    intro q1 hq1 q2 hq2 heq
    have hs1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hq1).2
    have hs2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hq2).2
    have h2eq : q1.2 = q2.2 := heq
    have h1eq : q1.1 = q2.1 := by rw [← hs1, ← hs2, h2eq]
    cases q1; cases q2; simp only at h1eq h2eq; subst h1eq; subst h2eq; rfl
  have hsub : ((Finset.range (n + 1)).sigma Finset.HasAntidiagonal.antidiagonal).image f ⊆
      (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    rcases Finset.mem_sigma.mp hq with ⟨hk, hanti⟩
    rw [Finset.mem_range] at hk
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hanti
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    dsimp [f]
    omega
  rw [← Finset.sum_image (f := fun p : ℕ × ℕ =>
      ((PowerSeries.coeff p.1 F : ℚ) : ℝ) * x ^ p.1 * (((PowerSeries.coeff p.2 G : ℚ) : ℝ) * x ^ p.2))
    (g := f) (fun a ha b hb h => hinj ha hb h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => mul_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (hF p.1)) (pow_nonneg hx p.1))
      (mul_nonneg (Rat.cast_nonneg.mpr (hG p.2)) (pow_nonneg hx p.2)))

lemma evalTrunc_pow_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) {F : PowerSeries ℚ} (hF : NonnegCoeff F) (e : ℕ) :
    evalTrunc n x (F ^ e) ≤ (evalTrunc n x F) ^ e := by
  induction e with
  | zero =>
    simp only [pow_zero]
    unfold evalTrunc
    rw [Finset.sum_eq_single 0]
    · simp [PowerSeries.coeff_one]
    · intro k _ hk; simp [PowerSeries.coeff_one, hk]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.succ_pos n))
  | succ e ih =>
    rw [pow_succ, pow_succ]
    calc evalTrunc n x (F ^ e * F)
        ≤ evalTrunc n x (F ^ e) * evalTrunc n x F :=
          evalTrunc_mul_le_clean n hx (nonnegCoeff_pow hF e) hF
      _ ≤ (evalTrunc n x F) ^ e * evalTrunc n x F :=
          mul_le_mul_of_nonneg_right ih (evalTrunc_nonneg n hx hF)

lemma evalTrunc_prod_le {ι : Type*} (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (S : Finset ι)
    (F : ι → PowerSeries ℚ) (hF : ∀ i ∈ S, NonnegCoeff (F i)) :
    evalTrunc n x (∏ i ∈ S, F i) ≤ ∏ i ∈ S, evalTrunc n x (F i) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    unfold evalTrunc
    rw [Finset.sum_eq_single 0]
    · simp [PowerSeries.coeff_one]
    · intro k _ hk; simp [PowerSeries.coeff_one, hk]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.succ_pos n))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hFa := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, NonnegCoeff (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    calc evalTrunc n x (F a * ∏ i ∈ s, F i)
        ≤ evalTrunc n x (F a) * evalTrunc n x (∏ i ∈ s, F i) :=
          evalTrunc_mul_le_clean n hx hFa (nonnegCoeff_prod s F hFs)
      _ ≤ evalTrunc n x (F a) * ∏ i ∈ s, evalTrunc n x (F i) :=
          mul_le_mul_of_nonneg_left (ih hFs) (evalTrunc_nonneg n hx hFa)

lemma evalTrunc_one_add_X_pow_le (n m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    evalTrunc n x (1 + (PowerSeries.X : PowerSeries ℚ) ^ m) ≤ 1 + x ^ m := by
  unfold evalTrunc
  have h1 : ∀ k ∈ Finset.range (n + 1),
      ((PowerSeries.coeff k (1 + (PowerSeries.X : PowerSeries ℚ) ^ m) : ℚ) : ℝ) * x ^ k =
        (if k = 0 then 1 else 0) + (if k = m then x ^ m else 0) := by
    intro k _
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, Rat.cast_add]
    by_cases h0 : k = 0
    · subst h0; simp [show (0 : ℕ) ≠ m by omega]
    · by_cases hm' : k = m
      · subst hm'; simp [h0]
      · simp [h0, hm']
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have hs1 : ∑ k ∈ Finset.range (n + 1), (if k = 0 then (1 : ℝ) else 0) = 1 := by simp
  have hs2 : ∑ k ∈ Finset.range (n + 1), (if k = m then x ^ m else 0) ≤ x ^ m := by
    by_cases hmn : m < n + 1
    · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) m (fun _ => x ^ m), if_pos (Finset.mem_range.mpr hmn)]
    · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) m (fun _ => x ^ m), if_neg (by simpa using hmn)]
      exact pow_nonneg hx m
  linarith

lemma evalTrunc_geomSeries_le (n m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    evalTrunc n x (geomSeries m) ≤ (1 - x ^ m)⁻¹ := by
  unfold evalTrunc
  have hxm1 : x ^ m < 1 := pow_lt_one₀ hx0 hx1 (by omega)
  have hsub : ∑ k ∈ Finset.range (n + 1), ((PowerSeries.coeff k (geomSeries m) : ℚ) : ℝ) * x ^ k ≤
      ∑ r ∈ Finset.range (n + 1), (x ^ m) ^ r := by
    have hfilt : ∑ k ∈ Finset.range (n + 1), ((PowerSeries.coeff k (geomSeries m) : ℚ) : ℝ) * x ^ k =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => m ∣ k), x ^ k := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k => m ∣ k)]
      have hzero : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ m ∣ k),
          ((PowerSeries.coeff k (geomSeries m) : ℚ) : ℝ) * x ^ k = 0 := by
        refine Finset.sum_eq_zero (fun k hk => ?_)
        have hnd := (Finset.mem_filter.mp hk).2
        simp [geomSeries, hnd]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hd := (Finset.mem_filter.mp hk).2
      simp [geomSeries, hd]
    rw [hfilt]
    have hbij : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => m ∣ k), x ^ k =
        ∑ r ∈ ((Finset.range (n + 1)).filter (fun k => m ∣ k)).image (· / m), (x ^ m) ^ r := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun k hk => ?_)
        have hd := (Finset.mem_filter.mp hk).2
        rw [← pow_mul, Nat.mul_div_cancel' hd]
      · intro a ha b hb heq
        dsimp only at heq
        have hda := (Finset.mem_filter.mp ha).2
        have hdb := (Finset.mem_filter.mp hb).2
        rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, heq]
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (pow_nonneg hx0 m) _)
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
    have hkn := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    rw [Finset.mem_range]
    exact lt_of_le_of_lt (Nat.div_le_self k m) hkn
  have hgeom : ∑ r ∈ Finset.range (n + 1), (x ^ m) ^ r ≤ (1 - x ^ m)⁻¹ := by
    have h1 := geom_sum_mul (x ^ m) (n + 1)
    have hpos : 0 < 1 - x ^ m := by linarith
    rw [← one_div, le_div_iff₀ hpos]
    have hnn : 0 ≤ (x ^ m) ^ (n + 1) := pow_nonneg (pow_nonneg hx0 m) _
    linarith
  exact le_trans hsub hgeom

/-! #### Bridge from truncated lists (`prodT`) to `PowerSeries ℚ` -/

noncomputable def P_prod (n : ℕ) : PowerSeries ℚ :=
  ∏ m ∈ Finset.Icc 1 n,
    ((1 + (PowerSeries.X : PowerSeries ℚ) ^ m) * (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹) ^
      (Nat.divisors m).card

def Matches (n : ℕ) (f : List ℕ) (F : PowerSeries ℚ) : Prop :=
  ∀ i ≤ n, (f.getD i 0 : ℚ) = PowerSeries.coeff i F

lemma getD_map_range (n : ℕ) (h : ℕ → ℕ) {i : ℕ} (hi : i ≤ n) :
    ((List.range (n + 1)).map h).getD i 0 = h i := by
  rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp

lemma matches_oneT (n : ℕ) : Matches n (OMA.S_oeis_a301554.oneT n) 1 := by
  intro i hi
  unfold OMA.S_oeis_a301554.oneT
  rw [getD_map_range n _ hi, PowerSeries.coeff_one]
  split_ifs <;> simp

lemma matches_factor (n k : ℕ) (hk : 1 ≤ k) :
    Matches n (OMA.S_oeis_a301554.factor n k)
      ((1 + (PowerSeries.X : PowerSeries ℚ) ^ k) * (1 - (PowerSeries.X : PowerSeries ℚ) ^ k)⁻¹) := by
  intro i hi
  unfold OMA.S_oeis_a301554.factor
  rw [getD_map_range n _ hi, inv_one_sub_X_pow k hk, add_mul, one_mul, map_add, coeff_X_pow_mul]
  simp only [geomSeries, PowerSeries.coeff_mk]
  by_cases hi0 : i = 0
  · subst hi0
    have hnk : ¬ k ≤ 0 := by omega
    rw [if_pos rfl, if_neg hnk]
    simp
  · rw [if_neg hi0]
    by_cases hki : k ∣ i
    · have hkle : k ≤ i := Nat.le_of_dvd (by omega) hki
      have hdvd_sub : k ∣ i - k := by
        rcases hki with ⟨c, hc⟩
        refine ⟨c - 1, ?_⟩
        rw [Nat.mul_sub_left_distrib, mul_one, ← hc]
      rw [if_pos hki, if_pos hki, if_pos hkle, if_pos hdvd_sub]
      norm_num
    · rw [if_neg hki, if_neg hki]
      by_cases hkle : k ≤ i
      · have hndvd_sub : ¬ k ∣ i - k := by
          intro ⟨c, hc⟩
          apply hki
          refine ⟨c + 1, ?_⟩
          rw [mul_add, mul_one, ← hc, Nat.sub_add_cancel hkle]
        rw [if_pos hkle, if_neg hndvd_sub]
        norm_num
      · rw [if_neg hkle]
        norm_num

lemma matches_mulT {n : ℕ} {f g : List ℕ} {F G : PowerSeries ℚ}
    (hf : Matches n f F) (hg : Matches n g G) :
    Matches n (OMA.S_oeis_a301554.mulT n f g) (F * G) := by
  intro m hm
  unfold OMA.S_oeis_a301554.mulT
  rw [getD_map_range n _ hm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j G) m]
  push_cast
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hf i (le_trans him hm), hg (m - i) (by omega)]

lemma matches_powT {n : ℕ} {f : List ℕ} {F : PowerSeries ℚ}
    (hf : Matches n f F) (e : ℕ) :
    Matches n (OMA.S_oeis_a301554.powT n f e) (F ^ e) := by
  induction e with
  | zero =>
    simpa [OMA.S_oeis_a301554.powT] using matches_oneT n
  | succ e ih =>
    unfold OMA.S_oeis_a301554.powT at ih ⊢
    rw [Function.iterate_succ_apply', pow_succ']
    exact matches_mulT hf ih

lemma matches_prodT_aux (n m : ℕ) :
    Matches n
      ((List.range m).foldl
        (fun acc k => OMA.S_oeis_a301554.mulT n acc
          (OMA.S_oeis_a301554.powT n (OMA.S_oeis_a301554.factor n (k + 1)) (Nat.divisors (k + 1)).card))
        (OMA.S_oeis_a301554.oneT n))
      (∏ k ∈ Finset.Icc 1 m,
        ((1 + (PowerSeries.X : PowerSeries ℚ) ^ k) * (1 - (PowerSeries.X : PowerSeries ℚ) ^ k)⁻¹) ^
          (Nat.divisors k).card) := by
  induction m with
  | zero =>
    simpa using matches_oneT n
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
    exact matches_mulT ih (matches_powT (matches_factor n (m + 1) (by omega)) _)

lemma a_eq_coeff (n : ℕ) :
    (OMA.S_oeis_a301554.a n : ℚ) = PowerSeries.coeff n (P_prod n) := by
  unfold OMA.S_oeis_a301554.a OMA.S_oeis_a301554.prodT P_prod
  exact matches_prodT_aux n n n (le_refl n)

lemma a_cast_eq_coeff (n : ℕ) :
    (OMA.S_oeis_a301554.a n : ℝ) = ((PowerSeries.coeff n (P_prod n) : ℚ) : ℝ) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (a_eq_coeff n)
  simpa using h

lemma a_mul_exp_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (OMA.S_oeis_a301554.a n : ℝ) * Real.exp (-(n : ℝ) * t) ≤
      ∏ m ∈ Finset.Icc 1 n,
        ((1 + Real.exp (-(m : ℝ) * t)) / (1 - Real.exp (-(m : ℝ) * t))) ^
          (Nat.divisors m).card := by
  rw [a_cast_eq_coeff n]
  set x := Real.exp (-t)
  have hx0 : 0 ≤ x := le_of_lt (Real.exp_pos _)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hP_nonneg : NonnegCoeff (P_prod n) := by
    refine nonnegCoeff_prod _ _ (fun m hm => ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [inv_one_sub_X_pow m hm1]
    exact nonnegCoeff_pow (nonnegCoeff_mul (nonnegCoeff_add nonnegCoeff_one (nonnegCoeff_X_pow m))
      (nonnegCoeff_geomSeries m)) _
  have hterm_le : ((PowerSeries.coeff n (P_prod n) : ℚ) : ℝ) * Real.exp (-(n : ℝ) * t) ≤
      evalTrunc n x (P_prod n) := by
    have hexp : Real.exp (-(n : ℝ) * t) = x ^ n := by
      dsimp [x]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp]
    unfold evalTrunc
    exact Finset.single_le_sum (f := fun k => ((PowerSeries.coeff k (P_prod n) : ℚ) : ℝ) * x ^ k)
      (fun k _ => mul_nonneg (Rat.cast_nonneg.mpr (hP_nonneg k)) (pow_nonneg hx0 k))
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have heval_le : evalTrunc n x (P_prod n) ≤
      ∏ m ∈ Finset.Icc 1 n,
        ((1 + x ^ m) * (1 - x ^ m)⁻¹) ^ (Nat.divisors m).card := by
    calc evalTrunc n x (P_prod n)
        ≤ ∏ m ∈ Finset.Icc 1 n,
            evalTrunc n x (((1 + (PowerSeries.X : PowerSeries ℚ) ^ m) *
              (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹) ^ (Nat.divisors m).card) := by
          refine evalTrunc_prod_le n hx0 _ _ (fun m hm => ?_)
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          rw [inv_one_sub_X_pow m hm1]
          exact nonnegCoeff_pow (nonnegCoeff_mul (nonnegCoeff_add nonnegCoeff_one (nonnegCoeff_X_pow m))
            (nonnegCoeff_geomSeries m)) _
      _ ≤ ∏ m ∈ Finset.Icc 1 n, ((1 + x ^ m) * (1 - x ^ m)⁻¹) ^ (Nat.divisors m).card := by
          refine Finset.prod_le_prod (fun m hm => ?_) (fun m hm => ?_)
          · have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            rw [inv_one_sub_X_pow m hm1]
            exact evalTrunc_nonneg n hx0 (nonnegCoeff_pow
              (nonnegCoeff_mul (nonnegCoeff_add nonnegCoeff_one (nonnegCoeff_X_pow m))
                (nonnegCoeff_geomSeries m)) _)
          · have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            rw [inv_one_sub_X_pow m hm1]
            have hfac_nn : NonnegCoeff ((1 + (PowerSeries.X : PowerSeries ℚ) ^ m) * geomSeries m) :=
              nonnegCoeff_mul (nonnegCoeff_add nonnegCoeff_one (nonnegCoeff_X_pow m))
                (nonnegCoeff_geomSeries m)
            calc evalTrunc n x (((1 + (PowerSeries.X : PowerSeries ℚ) ^ m) * geomSeries m) ^
                    (Nat.divisors m).card)
                ≤ (evalTrunc n x ((1 + (PowerSeries.X : PowerSeries ℚ) ^ m) * geomSeries m)) ^
                    (Nat.divisors m).card := evalTrunc_pow_le n hx0 hfac_nn _
              _ ≤ ((1 + x ^ m) * (1 - x ^ m)⁻¹) ^ (Nat.divisors m).card := by
                  refine pow_le_pow_left₀ (evalTrunc_nonneg n hx0 hfac_nn) ?_ _
                  calc evalTrunc n x ((1 + (PowerSeries.X : PowerSeries ℚ) ^ m) * geomSeries m)
                      ≤ evalTrunc n x (1 + (PowerSeries.X : PowerSeries ℚ) ^ m) *
                          evalTrunc n x (geomSeries m) :=
                        evalTrunc_mul_le_clean n hx0
                          (nonnegCoeff_add nonnegCoeff_one (nonnegCoeff_X_pow m))
                          (nonnegCoeff_geomSeries m)
                    _ ≤ (1 + x ^ m) * (1 - x ^ m)⁻¹ :=
                        mul_le_mul (evalTrunc_one_add_X_pow_le n m hm1 hx0)
                          (evalTrunc_geomSeries_le n m hm1 hx0 hx1)
                          (evalTrunc_nonneg n hx0 (nonnegCoeff_geomSeries m))
                          (by positivity)
  have hprod_eq : ∏ m ∈ Finset.Icc 1 n, ((1 + x ^ m) * (1 - x ^ m)⁻¹) ^ (Nat.divisors m).card =
      ∏ m ∈ Finset.Icc 1 n,
        ((1 + Real.exp (-(m : ℝ) * t)) / (1 - Real.exp (-(m : ℝ) * t))) ^ (Nat.divisors m).card := by
    refine Finset.prod_congr rfl (fun m _ => ?_)
    have hpow : x ^ m = Real.exp (-(m : ℝ) * t) := by
      dsimp [x]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow, div_eq_mul_inv]
  linarith [hterm_le, heval_le, hprod_eq]

lemma log_a_le (n : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Real.log (OMA.S_oeis_a301554.a n : ℝ) ≤
      (n : ℝ) * t + (Real.pi ^ 2 / (4 * t)) * (Real.log (1 / t) + 2) := by
  by_cases ha : (OMA.S_oeis_a301554.a n : ℝ) ≤ 0
  · have ha0 : (OMA.S_oeis_a301554.a n : ℝ) = 0 :=
      le_antisymm ha (Nat.cast_nonneg _)
    rw [ha0, Real.log_zero]
    have hlogt : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [one_le_div ht]; exact ht1)
    positivity
  · push_neg at ha
    have hbound := a_mul_exp_le n ht
    have hlog := Real.log_le_log (mul_pos ha (Real.exp_pos _)) hbound
    rw [Real.log_mul (ne_of_gt ha) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
    rw [Real.log_prod (fun m hm => by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have hexp1 : Real.exp (-(m : ℝ) * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      exact ne_of_gt (pow_pos (div_pos (by linarith [Real.exp_pos (-(m : ℝ) * t)]) (by linarith)) _))] at hlog
    simp_rw [Real.log_pow] at hlog
    have hsum_bound : ∑ m ∈ Finset.Icc 1 n,
        ((Nat.divisors m).card : ℝ) *
          Real.log ((1 + Real.exp (-(m : ℝ) * t)) / (1 - Real.exp (-(m : ℝ) * t))) ≤
        (Real.pi ^ 2 / (4 * t)) * (Real.log (1 / t) + 2) := by
      have hterm_tendsto : ∀ m ∈ Finset.Icc 1 n,
          Tendsto (fun R : ℕ =>
            ((Nat.divisors m).card : ℝ) *
              (2 * ∑ r ∈ Finset.range R, (Real.exp (-(m : ℝ) * t)) ^ (2 * r + 1) / (2 * r + 1 : ℝ)))
            atTop
            (nhds (((Nat.divisors m).card : ℝ) *
              Real.log ((1 + Real.exp (-(m : ℝ) * t)) / (1 - Real.exp (-(m : ℝ) * t))))) := by
        intro m hm
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        set u := Real.exp (-(m : ℝ) * t)
        have hu0 : 0 < u := Real.exp_pos _
        have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
        have hconv : Tendsto (fun R : ℕ => 2 * ∑ r ∈ Finset.range R, u ^ (2 * r + 1) / (2 * r + 1 : ℝ))
            atTop (nhds (Real.log ((1 + u) / (1 - u)))) := by
          have hzero : Tendsto (fun R : ℕ => 2 * u ^ (2 * R + 1) / (1 - u ^ 2)) atTop (nhds 0) := by
            have hp : Tendsto (fun R : ℕ => u ^ (2 * R + 1)) atTop (nhds 0) :=
              (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hu0) hu1).comp
                (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩))
            simpa using (hp.const_mul 2).div_const (1 - u ^ 2)
          rw [Metric.tendsto_atTop] at hzero ⊢
          intro ε hε
          rcases hzero ε hε with ⟨R0, hR0⟩
          refine ⟨R0, fun R hR => ?_⟩
          have hb := log_one_add_div_one_sub_bounds u hu0 hu1 R
          have hdist := hR0 R hR
          have hdenu : 0 < 1 - u ^ 2 := by nlinarith
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hb.1])]
          linarith [hb.2]
        exact hconv.const_mul _
      have hsum_tendsto := tendsto_finset_sum (Finset.Icc 1 n) hterm_tendsto
      refine le_of_tendsto hsum_tendsto (Filter.Eventually.of_forall (fun R => ?_))
      have hswap : ∑ m ∈ Finset.Icc 1 n,
            ((Nat.divisors m).card : ℝ) *
              (2 * ∑ r ∈ Finset.range R, (Real.exp (-(m : ℝ) * t)) ^ (2 * r + 1) / (2 * r + 1 : ℝ)) =
          2 * ∑ r ∈ Finset.range R, (1 / ((2 * r + 1 : ℕ) : ℝ)) *
            ∑ m ∈ Finset.Icc 1 n, ((Nat.divisors m).card : ℝ) *
              Real.exp (-(m : ℝ) * (((2 * r + 1 : ℕ) : ℝ) * t)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun m _ => ?_))
        rw [← Real.exp_nat_mul]
        push_cast
        have : (2 * (r : ℝ) + 1) * (-(m : ℝ) * t) = -(m : ℝ) * ((2 * (r : ℝ) + 1) * t) := by ring
        rw [this]
        ring
      rw [hswap]
      have hterm_le : ∀ r ∈ Finset.range R,
          (1 / ((2 * r + 1 : ℕ) : ℝ)) *
            ∑ m ∈ Finset.Icc 1 n, ((Nat.divisors m).card : ℝ) *
              Real.exp (-(m : ℝ) * (((2 * r + 1 : ℕ) : ℝ) * t)) ≤
          (1 / ((2 * r + 1 : ℕ) : ℝ) ^ 2) * ((Real.log (1 / t) + 2) / t) := by
        intro r _
        set s := ((2 * r + 1 : ℕ) : ℝ) * t
        have hs : 0 < s := by positivity
        have hst : t ≤ s := by
          have h1 : (1 : ℝ) ≤ (2 * r + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * r + 1)
          dsimp [s]; nlinarith
        have hlog1 : 1 + Real.log (1 + 1 / s) ≤ Real.log (1 / t) + 2 := by
          have h1 : 1 + 1 / s ≤ 2 / t := by
            have : 1 / s ≤ 1 / t := div_le_div_of_nonneg_left zero_le_one ht hst
            have : (1 : ℝ) ≤ 1 / t := by rw [one_le_div ht]; exact ht1
            linarith [show 2 / t = 1 / t + 1 / t by ring]
          have h2 : Real.log (1 + 1 / s) ≤ Real.log (2 / t) :=
            Real.log_le_log (by positivity) h1
          have h3 : Real.log (2 / t) = Real.log 2 + Real.log (1 / t) := by
            rw [show 2 / t = 2 * (1 / t) by ring, Real.log_mul two_ne_zero (ne_of_gt (div_pos one_pos ht))]
          have hlog2 : Real.log 2 ≤ 1 := by
            linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
          linarith
        calc (1 / ((2 * r + 1 : ℕ) : ℝ)) *
              ∑ m ∈ Finset.Icc 1 n, ((Nat.divisors m).card : ℝ) * Real.exp (-(m : ℝ) * s)
            ≤ (1 / ((2 * r + 1 : ℕ) : ℝ)) * ((1 + Real.log (1 + 1 / s)) / s) :=
              mul_le_mul_of_nonneg_left (sum_divisors_exp_le n s hs) (by positivity)
          _ ≤ (1 / ((2 * r + 1 : ℕ) : ℝ)) * ((Real.log (1 / t) + 2) / s) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog1 (le_of_lt hs)) (by positivity)
          _ = (1 / ((2 * r + 1 : ℕ) : ℝ) ^ 2) * ((Real.log (1 / t) + 2) / t) := by
              dsimp [s]; ring
      calc 2 * ∑ r ∈ Finset.range R, (1 / ((2 * r + 1 : ℕ) : ℝ)) *
            ∑ m ∈ Finset.Icc 1 n, ((Nat.divisors m).card : ℝ) *
              Real.exp (-(m : ℝ) * (((2 * r + 1 : ℕ) : ℝ) * t))
          ≤ 2 * ∑ r ∈ Finset.range R, (1 / ((2 * r + 1 : ℕ) : ℝ) ^ 2) * ((Real.log (1 / t) + 2) / t) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by norm_num)
        _ = 2 * (∑ r ∈ Finset.range R, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 2) * ((Real.log (1 / t) + 2) / t) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ 2 * (Real.pi ^ 2 / 8) * ((Real.log (1 / t) + 2) / t) := by
            have hlogt : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [one_le_div ht]; exact ht1)
            have hfac : 0 ≤ (Real.log (1 / t) + 2) / t := by positivity
            have hsq := sum_odd_inv_sq_le R
            nlinarith
        _ = (Real.pi ^ 2 / (4 * t)) * (Real.log (1 / t) + 2) := by ring
    linarith

/-! #### Lower bound on `a n` via single-term product + binary powers -/

lemma coeff_mul_ge_of_nonneg {F G : PowerSeries ℚ} (hF : NonnegCoeff F) (hG : NonnegCoeff G)
    (i j : ℕ) :
    PowerSeries.coeff i F * PowerSeries.coeff j G ≤ PowerSeries.coeff (i + j) (F * G) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G)
    (a := (i, j))
    (fun p _ => mul_nonneg (hF p.1) (hG p.2))
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)

lemma coeff_prod_ge_of_nonneg {ι : Type*} (S : Finset ι) (F : ι → PowerSeries ℚ) (w : ι → ℕ)
    (hF : ∀ i ∈ S, NonnegCoeff (F i)) :
    ∏ i ∈ S, PowerSeries.coeff (w i) (F i) ≤ PowerSeries.coeff (∑ i ∈ S, w i) (∏ i ∈ S, F i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [PowerSeries.coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hFa := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, NonnegCoeff (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    calc PowerSeries.coeff (w a) (F a) * ∏ i ∈ s, PowerSeries.coeff (w i) (F i)
        ≤ PowerSeries.coeff (w a) (F a) * PowerSeries.coeff (∑ i ∈ s, w i) (∏ i ∈ s, F i) :=
          mul_le_mul_of_nonneg_left (ih hFs) (hFa (w a))
      _ ≤ PowerSeries.coeff (w a + ∑ i ∈ s, w i) (F a * ∏ i ∈ s, F i) :=
          coeff_mul_ge_of_nonneg hFa (nonnegCoeff_prod s F hFs) (w a) (∑ i ∈ s, w i)

lemma coeff_binary_prod_ge_one (L R : ℕ) (hR : R < 2 ^ L) :
    1 ≤ PowerSeries.coeff R (∏ j ∈ Finset.range L, (1 + (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ j))) := by
  induction L generalizing R with
  | zero =>
    have hR0 : R = 0 := by omega
    subst hR0
    simp [PowerSeries.coeff_one]
  | succ L ih =>
    rw [Finset.prod_range_succ]
    have hnnL : NonnegCoeff (∏ j ∈ Finset.range L, (1 + (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ j))) :=
      nonnegCoeff_prod _ _ (fun _ _ => nonnegCoeff_add nonnegCoeff_one (nonnegCoeff_X_pow _))
    have hnn1 : NonnegCoeff (1 + (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ L)) :=
      nonnegCoeff_add nonnegCoeff_one (nonnegCoeff_X_pow _)
    by_cases hlt : R < 2 ^ L
    · have h := coeff_mul_ge_of_nonneg hnnL hnn1 R 0
      rw [add_zero, coeff_zero_one_add_X_pow (2 ^ L) (Nat.one_le_two_pow), mul_one] at h
      exact le_trans (ih R hlt) h
    · have hsub : R - 2 ^ L < 2 ^ L := by
        have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [pow_succ]; omega
        omega
      have h := coeff_mul_ge_of_nonneg hnnL hnn1 (R - 2 ^ L) (2 ^ L)
      rw [show R - 2 ^ L + 2 ^ L = R by omega] at h
      have hX : PowerSeries.coeff (2 ^ L) (1 + (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ L)) = 1 := by
        rw [map_add, PowerSeries.coeff_one, if_neg (by positivity), PowerSeries.coeff_X_pow, if_pos rfl, zero_add]
      rw [hX, mul_one] at h
      exact le_trans (ih (R - 2 ^ L) hsub) h

def expPrime (n m : ℕ) : ℕ :=
  (Nat.divisors m).card -
    if m ∈ (Finset.range (Nat.log 2 n + 1)).image (fun j => 2 ^ j) then 1 else 0

lemma a_ge_prod_choose (n M : ℕ) (hn : 1 ≤ n) (hMn : M ≤ n) (k r : ℕ → ℕ)
    (hk : ∀ m ∈ Finset.Icc 1 M, k m ≤ expPrime n m)
    (hW : ∑ m ∈ Finset.Icc 1 M, m * (k m + r m) ≤ n) :
    ∏ m ∈ Finset.Icc 1 M,
        ((Nat.choose (expPrime n m) (k m) : ℝ) *
          (Nat.choose ((Nat.divisors m).card - 1 + r m) (r m) : ℝ)) ≤
      (OMA.S_oeis_a301554.a n : ℝ) := by
  rw [a_cast_eq_coeff n]
  set L := Nat.log 2 n + 1
  set pow2Set := (Finset.range L).image (fun j => 2 ^ j)
  have hpow2_sub : pow2Set ⊆ Finset.Icc 1 n := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    refine ⟨Nat.one_le_two_pow, ?_⟩
    exact Nat.pow_le_of_le_log (by omega) (by omega)
  have hbin_prod :
      ∏ m ∈ Finset.Icc 1 n, (1 + (PowerSeries.X : PowerSeries ℚ) ^ m) ^ (if m ∈ pow2Set then 1 else 0) =
      ∏ j ∈ Finset.range L, (1 + (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ j)) := by
    have h1 : ∏ m ∈ Finset.Icc 1 n,
          (1 + (PowerSeries.X : PowerSeries ℚ) ^ m) ^ (if m ∈ pow2Set then 1 else 0) =
        ∏ m ∈ pow2Set, (1 + (PowerSeries.X : PowerSeries ℚ) ^ m) := by
      rw [← Finset.prod_subset hpow2_sub]
      · refine Finset.prod_congr rfl (fun m hm => by simp [hm])
      · intro m _ hm; simp [hm]
    rw [h1]
    rw [Finset.prod_image]
    intro a _ b _ hab
    exact Nat.pow_right_injective (by norm_num) hab
  let B : PowerSeries ℚ := ∏ j ∈ Finset.range L, (1 + (PowerSeries.X : PowerSeries ℚ) ^ (2 ^ j))
  let Q : PowerSeries ℚ := ∏ m ∈ Finset.Icc 1 n,
    ((1 + (PowerSeries.X : PowerSeries ℚ) ^ m) ^ (expPrime n m) *
      (geomSeries m) ^ ((Nat.divisors m).card))
  have hP_eq : P_prod n = B * Q := by
    dsimp [P_prod, B, Q]
    rw [← hbin_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun m hm => ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hd1 : 1 ≤ (Nat.divisors m).card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    rw [inv_one_sub_X_pow m hm1, mul_pow]
    have hexp : (if m ∈ pow2Set then 1 else 0) + expPrime n m = (Nat.divisors m).card := by
      dsimp [expPrime, pow2Set, L]
      split_ifs <;> omega
    rw [← mul_assoc, ← pow_add, hexp]
  have hB_nn : NonnegCoeff B :=
    nonnegCoeff_prod _ _ (fun _ _ => nonnegCoeff_add nonnegCoeff_one (nonnegCoeff_X_pow _))
  have hQ_nn : NonnegCoeff Q :=
    nonnegCoeff_prod _ _ (fun m _ => nonnegCoeff_mul
      (nonnegCoeff_pow (nonnegCoeff_add nonnegCoeff_one (nonnegCoeff_X_pow m)) _)
      (nonnegCoeff_pow (nonnegCoeff_geomSeries m) _))
  set W := ∑ m ∈ Finset.Icc 1 M, m * (k m + r m)
  set R := n - W
  have hRL : R < 2 ^ L := by
    have hlt : n < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) n
    omega
  have hB_ge : (1 : ℚ) ≤ PowerSeries.coeff R B := coeff_binary_prod_ge_one L R hRL
  let w : ℕ → ℕ := fun m => if m ≤ M then m * (k m + r m) else 0
  have hw_sum : ∑ m ∈ Finset.Icc 1 n, w m = W := by
    have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hMn
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun m hm => by simp [w, (Finset.mem_Icc.mp hm).2])
    · intro m hm hnot
      have : ¬ m ≤ M := by
        intro hle; apply hnot
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, hle⟩
      simp [w, this]
  have hQ_ge : ∏ m ∈ Finset.Icc 1 M,
        ((Nat.choose (expPrime n m) (k m) : ℚ) *
          (Nat.choose ((Nat.divisors m).card - 1 + r m) (r m) : ℚ)) ≤
      PowerSeries.coeff W Q := by
    have hprod_ge := coeff_prod_ge_of_nonneg (Finset.Icc 1 n)
      (fun m => (1 + (PowerSeries.X : PowerSeries ℚ) ^ m) ^ (expPrime n m) *
        (geomSeries m) ^ ((Nat.divisors m).card)) w
      (fun m _ => nonnegCoeff_mul
        (nonnegCoeff_pow (nonnegCoeff_add nonnegCoeff_one (nonnegCoeff_X_pow m)) _)
        (nonnegCoeff_pow (nonnegCoeff_geomSeries m) _))
    rw [hw_sum] at hprod_ge
    refine le_trans ?_ hprod_ge
    have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hMn
    have hrest : ∏ m ∈ Finset.Icc 1 M,
          ((Nat.choose (expPrime n m) (k m) : ℚ) *
            (Nat.choose ((Nat.divisors m).card - 1 + r m) (r m) : ℚ)) =
        ∏ m ∈ Finset.Icc 1 n,
          (if m ≤ M then
            (Nat.choose (expPrime n m) (k m) : ℚ) *
              (Nat.choose ((Nat.divisors m).card - 1 + r m) (r m) : ℚ)
          else 1) := by
      rw [← Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl (fun m hm => by simp [(Finset.mem_Icc.mp hm).2])
      · intro m hm hnot
        have : ¬ m ≤ M := fun hle => hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, hle⟩)
        simp [this]
    rw [hrest]
    refine Finset.prod_le_prod (fun m _ => by split_ifs <;> positivity) (fun m hm => ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    by_cases hmM : m ≤ M
    · rw [if_pos hmM]
      simp only [w, if_pos hmM]
      have hfac := coeff_mul_ge_of_nonneg
        (nonnegCoeff_pow (nonnegCoeff_add nonnegCoeff_one (nonnegCoeff_X_pow m)) (expPrime n m))
        (nonnegCoeff_pow (nonnegCoeff_geomSeries m) ((Nat.divisors m).card))
        (m * k m) (m * r m)
      rw [show m * k m + m * r m = m * (k m + r m) by ring] at hfac
      rw [coeff_one_add_X_pow_pow_clean m (expPrime n m) (k m) hm1
        (hk m (Finset.mem_Icc.mpr ⟨hm1, hmM⟩))] at hfac
      have hd1 : 1 ≤ (Nat.divisors m).card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      have he_eq : (Nat.divisors m).card = ((Nat.divisors m).card - 1) + 1 := by omega
      rw [he_eq, coeff_geomSeries_pow_clean m ((Nat.divisors m).card - 1) (m * r m) hm1,
        if_pos (dvd_mul_right m (r m)), Nat.mul_div_cancel_left (r m) hm1, ← he_eq] at hfac
      exact hfac
    · rw [if_neg hmM]
      simp only [w, if_neg hmM]
      have h0 := coeff_mul_ge_of_nonneg
        (nonnegCoeff_pow (nonnegCoeff_add nonnegCoeff_one (nonnegCoeff_X_pow m)) (expPrime n m))
        (nonnegCoeff_pow (nonnegCoeff_geomSeries m) ((Nat.divisors m).card)) 0 0
      rw [add_zero, coeff_zero_pow_one (coeff_zero_one_add_X_pow m hm1),
        coeff_zero_pow_one (coeff_zero_geomSeries m), mul_one] at h0
      exact h0
  have ha_ge_q : ∏ m ∈ Finset.Icc 1 M,
        ((Nat.choose (expPrime n m) (k m) : ℚ) *
          (Nat.choose ((Nat.divisors m).card - 1 + r m) (r m) : ℚ)) ≤
      PowerSeries.coeff n (P_prod n) := by
    have hmul := coeff_mul_ge_of_nonneg hB_nn hQ_nn R W
    rw [show R + W = n by omega, ← hP_eq] at hmul
    calc ∏ m ∈ Finset.Icc 1 M,
          ((Nat.choose (expPrime n m) (k m) : ℚ) *
            (Nat.choose ((Nat.divisors m).card - 1 + r m) (r m) : ℚ))
        = 1 * ∏ m ∈ Finset.Icc 1 M,
            ((Nat.choose (expPrime n m) (k m) : ℚ) *
              (Nat.choose ((Nat.divisors m).card - 1 + r m) (r m) : ℚ)) := (one_mul _).symm
      _ ≤ PowerSeries.coeff R B * PowerSeries.coeff W Q :=
          mul_le_mul hB_ge hQ_ge (Finset.prod_nonneg (fun _ _ => by positivity)) (by linarith)
      _ ≤ PowerSeries.coeff n (P_prod n) := hmul
  have ha_ge_r : (((∏ m ∈ Finset.Icc 1 M,
        ((Nat.choose (expPrime n m) (k m) : ℚ) *
          (Nat.choose ((Nat.divisors m).card - 1 + r m) (r m) : ℚ))) : ℚ) : ℝ) ≤
      ((PowerSeries.coeff n (P_prod n) : ℚ) : ℝ) := Rat.cast_le.mpr ha_ge_q
  simpa only [Rat.cast_prod, Rat.cast_mul, Rat.cast_natCast] using ha_ge_r

/-! ### Section 4: Binomial and Negative Binomial Mode Bounds -/

lemma binom_mode_bound (N : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    let k := Nat.floor (((N : ℝ) + 1) * z / (1 + z))
    k ≤ N ∧ (1 + z) ^ N / ((N : ℝ) + 1) ≤ (Nat.choose N k : ℝ) * z ^ k := by
  intro k
  have hz_lt : z / (1 + z) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hk_lt : ((N : ℝ) + 1) * z / (1 + z) < (N : ℝ) + 1 := by
    have : ((N : ℝ) + 1) * z / (1 + z) = ((N : ℝ) + 1) * (z / (1 + z)) := by ring
    rw [this]
    nlinarith
  have hk_le_N : k ≤ N := by
    have : (k : ℝ) < (N : ℝ) + 1 := lt_of_le_of_lt (Nat.floor_le (by positivity)) hk_lt
    have hnat : k < N + 1 := by exact_mod_cast this
    omega
  refine ⟨hk_le_N, ?_⟩
  let b : ℕ → ℝ := fun j => (Nat.choose N j : ℝ) * z ^ j
  have hstep_up : ∀ j, j < k → b j ≤ b (j + 1) := by
    intro j hjk
    have hjN : j < N := lt_of_lt_of_le hjk hk_le_N
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ ((N : ℝ) + 1) * z / (1 + z) := by
      have hnat : j + 1 ≤ k := hjk
      have hfl : (k : ℝ) ≤ ((N : ℝ) + 1) * z / (1 + z) := Nat.floor_le (by positivity)
      exact le_trans (by exact_mod_cast hnat) hfl
    have hineq : ((j + 1 : ℕ) : ℝ) ≤ ((N - j : ℕ) : ℝ) * z := by
      rw [le_div_iff₀ (by linarith)] at hj1
      rw [Nat.cast_sub (le_of_lt hjN)]
      push_cast at hj1 ⊢
      linarith
    have hch : (Nat.choose N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (Nat.choose N j : ℝ) * ((N - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N j
    dsimp [b]
    rw [pow_succ]
    have h1 : (Nat.choose N j : ℝ) * ((j + 1 : ℕ) : ℝ) ≤
        (Nat.choose N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) * z := by
      rw [hch]; nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose N j)]
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hz0) j)
    have hjpos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    nlinarith
  have hstep_down : ∀ j, k ≤ j → j < N → b (j + 1) ≤ b j := by
    intro j hkj hjN
    have hj1 : ((N : ℝ) + 1) * z / (1 + z) < ((j + 1 : ℕ) : ℝ) := by
      have hfl := Nat.lt_floor_add_one (((N : ℝ) + 1) * z / (1 + z))
      have : (k : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ j + 1)
      linarith
    have hineq : ((N - j : ℕ) : ℝ) * z ≤ ((j + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (by linarith)] at hj1
      rw [Nat.cast_sub (le_of_lt hjN)]
      push_cast at hj1 ⊢
      linarith
    have hch : (Nat.choose N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (Nat.choose N j : ℝ) * ((N - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N j
    dsimp [b]
    rw [pow_succ]
    have h1 : (Nat.choose N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) * z ≤
        (Nat.choose N j : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      rw [hch]; nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose N j)]
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hz0) j)
    have hjpos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    nlinarith
  have hmax : ∀ j ∈ Finset.range (N + 1), b j ≤ b k := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hjk : j ≤ k
    · have hup : ∀ d, j + d ≤ k → b j ≤ b (j + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact le_trans (ih (by omega)) (hstep_up (j + d) (by omega))
      simpa [Nat.add_sub_of_le hjk] using hup (k - j) (by omega)
    · push_neg at hjk
      have hdn : ∀ d, k + d ≤ N → b (k + d) ≤ b k := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact le_trans (hstep_down (k + d) (by omega) (by omega)) (ih (by omega))
      simpa [Nat.add_sub_of_le (le_of_lt hjk)] using hdn (j - k) (by omega)
  have hsum : (1 + z) ^ N = ∑ j ∈ Finset.range (N + 1), b j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp [b]; ring
  have hle : (1 + z) ^ N ≤ ((N : ℝ) + 1) * b k := by
    rw [hsum]
    calc ∑ j ∈ Finset.range (N + 1), b j
        ≤ ∑ _j ∈ Finset.range (N + 1), b k := Finset.sum_le_sum hmax
      _ = ((N + 1 : ℕ) : ℝ) * b k := by simp
      _ = ((N : ℝ) + 1) * b k := by push_cast; ring
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma neg_binom_partial_sum_rec (e R : ℕ) (z : ℝ) :
    (1 - z) * ∑ r ∈ Finset.range (R + 1), (Nat.choose (e + 1 + r) r : ℝ) * z ^ r =
      (∑ r ∈ Finset.range (R + 1), (Nat.choose (e + r) r : ℝ) * z ^ r) -
        (Nat.choose (e + 1 + R) R : ℝ) * z ^ (R + 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rw [Finset.sum_range_succ _ (R + 1)]
    have hch : (Nat.choose (e + 1 + (R + 1)) (R + 1) : ℝ) =
        (Nat.choose (e + (R + 1)) (R + 1) : ℝ) + (Nat.choose (e + 1 + R) R : ℝ) := by
      have h1 : e + 1 + (R + 1) = (e + R + 1) + 1 := by omega
      have h2 : e + (R + 1) = e + R + 1 := by omega
      have h3 : e + 1 + R = e + R + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (e + R + 1) R]
      push_cast; ring
    rw [pow_succ z (R + 1), hch]
    ring

lemma choose_le_pow_self (a b : ℕ) : (Nat.choose (a + b) b : ℝ) ≤ ((b : ℝ) + 1) ^ a := by
  have hnat : Nat.choose (a + b) b ≤ (b + 1) ^ a := by
    induction a generalizing b with
    | zero => simp
    | succ a ih =>
      rw [← hockey_stick a b]
      calc ∑ s ∈ Finset.range (b + 1), Nat.choose (a + s) s
          ≤ ∑ _s ∈ Finset.range (b + 1), (b + 1) ^ a := by
            refine Finset.sum_le_sum (fun s hs => ?_)
            have hsb : s ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            exact le_trans (ih s) (Nat.pow_le_pow_left (by omega) a)
        _ = (b + 1) * (b + 1) ^ a := by simp
        _ = (b + 1) ^ (a + 1) := by rw [pow_succ']
  exact_mod_cast hnat

lemma tendsto_neg_binom_partial_sum (e : ℕ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    Tendsto (fun R : ℕ => ∑ r ∈ Finset.range (R + 1), (Nat.choose (e + r) r : ℝ) * z ^ r)
      atTop (nhds ((1 - z)⁻¹ ^ (e + 1))) := by
  induction e with
  | zero =>
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one]
    have hgeom := (hasSum_geometric_of_lt_one (le_of_lt hz0) hz1).tendsto_sum_nat
    exact hgeom.comp (tendsto_add_atTop_nat 1)
  | succ e ih =>
    have hrem : Tendsto (fun R : ℕ => (Nat.choose (e + 1 + R) R : ℝ) * z ^ (R + 1)) atTop (nhds 0) := by
      have hpoly : Tendsto (fun R : ℕ => ((R + 1 : ℕ) : ℝ) ^ (e + 1) * z ^ (R + 1)) atTop (nhds 0) := by
        have h1 : Tendsto (fun k : ℕ => (k : ℝ) ^ (e + 1) * z ^ k) atTop (nhds 0) := by
          set c := -Real.log z
          have hc : 0 < c := by dsimp [c]; linarith [Real.log_neg hz0 hz1]
          have hbound : ∀ k : ℕ, 1 ≤ k →
              (k : ℝ) ^ (e + 1) * z ^ k ≤
                ((Nat.factorial (e + 2) : ℝ) / c ^ (e + 2)) * ((k : ℝ)⁻¹) := by
            intro k hk
            have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
            have hexp_ge : (c * (k : ℝ)) ^ (e + 2) / (Nat.factorial (e + 2) : ℝ) ≤ Real.exp (c * (k : ℝ)) := by
              have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ c * (k : ℝ) by positivity) (e + 3)
              have hterm : (c * (k : ℝ)) ^ (e + 2) / (Nat.factorial (e + 2) : ℝ) ≤
                  ∑ i ∈ Finset.range (e + 3), (c * (k : ℝ)) ^ i / (Nat.factorial i : ℝ) :=
                Finset.single_le_sum (f := fun i => (c * (k : ℝ)) ^ i / (Nat.factorial i : ℝ))
                  (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
              linarith
            have hz_eq : z ^ k = (Real.exp (c * (k : ℝ)))⁻¹ := by
              rw [← Real.exp_neg, show -(c * (k : ℝ)) = (k : ℝ) * Real.log z by dsimp [c]; ring,
                Real.exp_nat_mul, Real.exp_log hz0]
            rw [hz_eq]
            have hinv : (Real.exp (c * (k : ℝ)))⁻¹ ≤
                ((c * (k : ℝ)) ^ (e + 2) / (Nat.factorial (e + 2) : ℝ))⁻¹ :=
              inv_anti₀ (by positivity) hexp_ge
            calc (k : ℝ) ^ (e + 1) * (Real.exp (c * (k : ℝ)))⁻¹
                ≤ (k : ℝ) ^ (e + 1) * ((c * (k : ℝ)) ^ (e + 2) / (Nat.factorial (e + 2) : ℝ))⁻¹ :=
                  mul_le_mul_of_nonneg_left hinv (by positivity)
              _ = ((Nat.factorial (e + 2) : ℝ) / c ^ (e + 2)) * (k : ℝ)⁻¹ := by
                  rw [inv_div, mul_pow, pow_succ (k : ℝ) (e + 1)]
                  field_simp [ne_of_gt hc, ne_of_gt hkpos]
          have htop : Tendsto (fun k : ℕ => ((Nat.factorial (e + 2) : ℝ) / c ^ (e + 2)) * ((k : ℝ)⁻¹))
              atTop (nhds 0) := by
            simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
              ((Nat.factorial (e + 2) : ℝ) / c ^ (e + 2))
          refine squeeze_zero' (Eventually.of_forall (fun k => by positivity)) ?_ htop
          filter_upwards [Filter.eventually_ge_atTop 1] with k hk
          exact hbound k hk
        exact h1.comp (tendsto_add_atTop_nat 1)
      refine squeeze_zero (fun R => by positivity) (fun R => ?_) hpoly
      have hch := choose_le_pow_self (e + 1) R
      have : ((R + 1 : ℕ) : ℝ) = (R : ℝ) + 1 := by push_cast; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hch (pow_nonneg (le_of_lt hz0) _)
    have hsub := ih.sub hrem
    rw [sub_zero] at hsub
    have hdiv := hsub.const_mul (1 - z)⁻¹
    have hval : (1 - z)⁻¹ * (1 - z)⁻¹ ^ (e + 1) = (1 - z)⁻¹ ^ (e + 1 + 1) := by rw [pow_succ']; ring
    rw [hval] at hdiv
    refine hdiv.congr (fun R => ?_)
    rw [← neg_binom_partial_sum_rec e R z]
    have hne : 1 - z ≠ 0 := by linarith
    field_simp [hne]

lemma add_one_mul_choose_eq' (a b : ℕ) :
    (a + 1) * Nat.choose a b = Nat.choose (a + 1) (b + 1) * (b + 1) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ b => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < b + 2)]
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      have h1 := ih b
      have h2 := ih (b + 1)
      have h4 : Nat.choose (a + 1) (b + 1) = Nat.choose a b + Nat.choose a (b + 1) :=
        Nat.choose_succ_succ a b
      calc (a + 1 + 1) * Nat.choose (a + 1) (b + 1)
          = (a + 1) * (Nat.choose a b + Nat.choose a (b + 1)) + Nat.choose (a + 1) (b + 1) := by
            rw [← h4]; ring
        _ = (a + 1) * Nat.choose a b + (a + 1) * Nat.choose a (b + 1) + Nat.choose (a + 1) (b + 1) := by ring
        _ = Nat.choose (a + 1) (b + 1) * (b + 1) + Nat.choose (a + 1) (b + 1 + 1) * (b + 1 + 1) +
              Nat.choose (a + 1) (b + 1) := by rw [h1, h2]
        _ = (Nat.choose (a + 1) (b + 1) + Nat.choose (a + 1) (b + 1 + 1)) * (b + 1 + 1) := by ring
        _ = Nat.choose (a + 1 + 1) (b + 1 + 1) * (b + 1 + 1) := by
            rw [← Nat.choose_succ_succ (a + 1) (b + 1)]

lemma neg_binom_mode_bound (N : ℕ) (hN : 1 ≤ N) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    let r := Nat.floor (((N : ℝ) - 1) * z / (1 - z))
    let μ := (N : ℝ) * z / (1 - z)
    (1 - z)⁻¹ ^ N / (4 * μ + 2) ≤ (Nat.choose (N - 1 + r) r : ℝ) * z ^ r := by
  intro r μ
  let c : ℕ → ℝ := fun j => (Nat.choose (N - 1 + j) j : ℝ) * z ^ j
  have hstep_up : ∀ j, j < r → c j ≤ c (j + 1) := by
    intro j hjr
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ ((N : ℝ) - 1) * z / (1 - z) := by
      have hnat : j + 1 ≤ r := hjr
      have hnonneg : 0 ≤ ((N : ℝ) - 1) * z / (1 - z) := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        exact div_nonneg (mul_nonneg (by linarith) (le_of_lt hz0)) (by linarith)
      have hfl : (r : ℝ) ≤ ((N : ℝ) - 1) * z / (1 - z) := Nat.floor_le hnonneg
      exact le_trans (by exact_mod_cast hnat) hfl
    have hineq : ((j + 1 : ℕ) : ℝ) ≤ ((N + j : ℕ) : ℝ) * z := by
      rw [le_div_iff₀ (by linarith)] at hj1
      push_cast at hj1 ⊢
      linarith
    have hch : (Nat.choose (N - 1 + (j + 1)) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (Nat.choose (N - 1 + j) j : ℝ) * ((N + j : ℕ) : ℝ) := by
      have h1 : N - 1 + (j + 1) = N + j := by omega
      have h2 : (N + j).choose (j + 1) * (j + 1) = (N + j).choose j * (N + j - j) :=
        Nat.choose_succ_right_eq (N + j) j
      have h3 : N + j - j = N := by omega
      have h4 : (N + j).choose j * N = (N - 1 + j).choose j * (N + j) := by
        have ha : (N + j).choose j = (N + j).choose N := by
          rw [← Nat.choose_symm (by omega : j ≤ N + j), show N + j - j = N by omega]
        have hb : (N - 1 + j).choose j = (N - 1 + j).choose (N - 1) := by
          rw [← Nat.choose_symm (by omega : j ≤ N - 1 + j), show N - 1 + j - j = N - 1 by omega]
        have hc := add_one_mul_choose_eq' (N - 1 + j) (N - 1)
        have hd : N - 1 + j + 1 = N + j := by omega
        have he : N - 1 + 1 = N := by omega
        rw [hd, he] at hc
        rw [ha, hb]; linarith
      rw [h1]
      have : (N + j).choose (j + 1) * (j + 1) = (N - 1 + j).choose j * (N + j) := by
        rw [h2, h3, h4]
      exact_mod_cast this
    dsimp [c]
    rw [pow_succ]
    have h1 : (Nat.choose (N - 1 + j) j : ℝ) * ((j + 1 : ℕ) : ℝ) ≤
        (Nat.choose (N - 1 + (j + 1)) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) * z := by
      rw [hch]; nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose (N - 1 + j) j)]
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hz0) j)
    have hjpos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    nlinarith
  have hstep_down : ∀ j, r ≤ j → c (j + 1) ≤ c j := by
    intro j hrj
    have hj1 : ((N : ℝ) - 1) * z / (1 - z) < ((j + 1 : ℕ) : ℝ) := by
      have hfl := Nat.lt_floor_add_one (((N : ℝ) - 1) * z / (1 - z))
      have : (r : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ j + 1)
      linarith
    have hineq : ((N + j : ℕ) : ℝ) * z ≤ ((j + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (by linarith)] at hj1
      push_cast at hj1 ⊢
      linarith
    have hch : (Nat.choose (N - 1 + (j + 1)) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (Nat.choose (N - 1 + j) j : ℝ) * ((N + j : ℕ) : ℝ) := by
      have h1 : N - 1 + (j + 1) = N + j := by omega
      have h2 : (N + j).choose (j + 1) * (j + 1) = (N + j).choose j * (N + j - j) :=
        Nat.choose_succ_right_eq (N + j) j
      have h3 : N + j - j = N := by omega
      have h4 : (N + j).choose j * N = (N - 1 + j).choose j * (N + j) := by
        have ha : (N + j).choose j = (N + j).choose N := by
          rw [← Nat.choose_symm (by omega : j ≤ N + j), show N + j - j = N by omega]
        have hb : (N - 1 + j).choose j = (N - 1 + j).choose (N - 1) := by
          rw [← Nat.choose_symm (by omega : j ≤ N - 1 + j), show N - 1 + j - j = N - 1 by omega]
        have hc := add_one_mul_choose_eq' (N - 1 + j) (N - 1)
        have hd : N - 1 + j + 1 = N + j := by omega
        have he : N - 1 + 1 = N := by omega
        rw [hd, he] at hc
        rw [ha, hb]; linarith
      rw [h1]
      have : (N + j).choose (j + 1) * (j + 1) = (N - 1 + j).choose j * (N + j) := by
        rw [h2, h3, h4]
      exact_mod_cast this
    dsimp [c]
    rw [pow_succ]
    have h1 : (Nat.choose (N - 1 + (j + 1)) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) * z ≤
        (Nat.choose (N - 1 + j) j : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      rw [hch]; nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose (N - 1 + j) j)]
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hz0) j)
    have hjpos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    nlinarith
  have hmax : ∀ j : ℕ, c j ≤ c r := by
    intro j
    by_cases hjr : j ≤ r
    · have hup : ∀ d, j + d ≤ r → c j ≤ c (j + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact le_trans (ih (by omega)) (hstep_up (j + d) (by omega))
      simpa [Nat.add_sub_of_le hjr] using hup (r - j) (by omega)
    · push_neg at hjr
      have hdn : ∀ d, c (r + d) ≤ c r := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          exact le_trans (hstep_down (r + d) (by omega)) ih
      simpa [Nat.add_sub_of_le (le_of_lt hjr)] using hdn (j - r)
  -- Markov's inequality on finite partial sums
  set R := Nat.floor (2 * μ) + 1
  have hμ0 : 0 < μ := by dsimp [μ]; exact div_pos (mul_pos (by exact_mod_cast hN) hz0) (by linarith)
  have hR_gt : 2 * μ < (R : ℝ) := by
    dsimp [R]; push_cast; exact Nat.lt_floor_add_one (2 * μ)
  have hR_le : (R : ℝ) ≤ 2 * μ + 1 := by
    dsimp [R]; push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ 2 * μ)]
  have hR_pos : (0 : ℝ) < R := by linarith
  have htail_le : ∀ T : ℕ, R ≤ T + 1 →
      ∑ j ∈ Finset.Ico R (T + 1), c j ≤ (1 / 2 : ℝ) * (1 - z)⁻¹ ^ N := by
    intro T hRT
    have hmean : ∑ j ∈ Finset.range (T + 1), (j : ℝ) * c j ≤ μ * (1 - z)⁻¹ ^ N := by
      have h1 : ∑ j ∈ Finset.range (T + 1), (j : ℝ) * c j =
          (N : ℝ) * z * ∑ s ∈ Finset.range T, (Nat.choose (N + s) s : ℝ) * z ^ s := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        dsimp [c]
        have hch : (Nat.choose (N - 1 + (s + 1)) (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ) =
            (Nat.choose (N + s) s : ℝ) * (N : ℝ) := by
          have h1 : N - 1 + (s + 1) = N + s := by omega
          have h2 := Nat.choose_succ_right_eq (N + s) s
          have h3 : N + s - s = N := by omega
          rw [h3] at h2
          rw [h1]
          exact_mod_cast h2
        calc ((s + 1 : ℕ) : ℝ) * ((Nat.choose (N - 1 + (s + 1)) (s + 1) : ℝ) * z ^ (s + 1))
            = ((Nat.choose (N - 1 + (s + 1)) (s + 1) : ℝ) * ((s + 1 : ℕ) : ℝ)) * (z ^ s * z) := by
              rw [pow_succ]; ring
          _ = ((Nat.choose (N + s) s : ℝ) * (N : ℝ)) * (z ^ s * z) := by rw [hch]
          _ = (N : ℝ) * z * ((Nat.choose (N + s) s : ℝ) * z ^ s) := by ring
      rw [h1]
      have hsum_le : ∑ s ∈ Finset.range T, (Nat.choose (N + s) s : ℝ) * z ^ s ≤ (1 - z)⁻¹ ^ (N + 1) := by
        have htend := tendsto_neg_binom_partial_sum N hz0 hz1
        have hmono : Monotone (fun k : ℕ => ∑ s ∈ Finset.range (k + 1), (Nat.choose (N + s) s : ℝ) * z ^ s) := by
          intro a b hab
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun _ _ _ => by positivity)
        cases T with
        | zero => simp; positivity
        | succ T => exact hmono.ge_of_tendsto htend T
      calc (N : ℝ) * z * ∑ s ∈ Finset.range T, (Nat.choose (N + s) s : ℝ) * z ^ s
          ≤ (N : ℝ) * z * (1 - z)⁻¹ ^ (N + 1) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = μ * (1 - z)⁻¹ ^ N := by
            dsimp [μ]; rw [pow_succ, div_eq_mul_inv]; ring
    have hmarkov : (R : ℝ) * ∑ j ∈ Finset.Ico R (T + 1), c j ≤
        ∑ j ∈ Finset.range (T + 1), (j : ℝ) * c j := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.Ico R (T + 1), (R : ℝ) * c j
          ≤ ∑ j ∈ Finset.Ico R (T + 1), (j : ℝ) * c j := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hRj : (R : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
            exact mul_le_mul_of_nonneg_right hRj (by dsimp [c]; positivity)
        _ ≤ ∑ j ∈ Finset.range (T + 1), (j : ℝ) * c j := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by dsimp [c]; positivity)
            intro j hj
            rw [Finset.mem_range]; exact (Finset.mem_Ico.mp hj).2
    have hdiv : ∑ j ∈ Finset.Ico R (T + 1), c j ≤ (μ / (R : ℝ)) * (1 - z)⁻¹ ^ N := by
      rw [show (μ / (R : ℝ)) * (1 - z)⁻¹ ^ N = (μ * (1 - z)⁻¹ ^ N) / (R : ℝ) by ring]
      rw [le_div_iff₀ hR_pos]
      linarith [hmarkov, hmean]
    have hhalf : μ / (R : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hR_pos (by norm_num)]
      linarith
    exact le_trans hdiv (mul_le_mul_of_nonneg_right hhalf (by positivity))
  have hhead : (1 / 2 : ℝ) * (1 - z)⁻¹ ^ N ≤ ∑ j ∈ Finset.range R, c j := by
    have htend : Tendsto (fun T : ℕ => ∑ j ∈ Finset.range (T + 1), c j) atTop (nhds ((1 - z)⁻¹ ^ N)) := by
      have h := tendsto_neg_binom_partial_sum (N - 1) hz0 hz1
      rw [show N - 1 + 1 = N by omega] at h
      exact h
    have hev : ∀ᶠ T in atTop, (1 - z)⁻¹ ^ N - (1 / 2 : ℝ) * (1 - z)⁻¹ ^ N ≤
        (∑ j ∈ Finset.range R, c j) + ((1 - z)⁻¹ ^ N - ∑ j ∈ Finset.range (T + 1), c j) := by
      filter_upwards [Filter.eventually_ge_atTop R] with T hT
      have hsplit : ∑ j ∈ Finset.range (T + 1), c j =
          (∑ j ∈ Finset.range R, c j) + ∑ j ∈ Finset.Ico R (T + 1), c j := by
        rw [Finset.sum_range_add_sum_Ico _ (by omega : R ≤ T + 1)]
      linarith [htail_le T (by omega)]
    have htend2 : Tendsto (fun T : ℕ =>
        (∑ j ∈ Finset.range R, c j) + ((1 - z)⁻¹ ^ N - ∑ j ∈ Finset.range (T + 1), c j))
        atTop (nhds ((∑ j ∈ Finset.range R, c j) + ((1 - z)⁻¹ ^ N - (1 - z)⁻¹ ^ N))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.sub htend)
    have hlim := ge_of_tendsto htend2 hev
    linarith
  have hRmax : (1 / 2 : ℝ) * (1 - z)⁻¹ ^ N ≤ (R : ℝ) * c r := by
    calc (1 / 2 : ℝ) * (1 - z)⁻¹ ^ N
        ≤ ∑ j ∈ Finset.range R, c j := hhead
      _ ≤ ∑ _j ∈ Finset.range R, c r := Finset.sum_le_sum (fun j _ => hmax j)
      _ = (R : ℝ) * c r := by simp
  have hden : 2 * (R : ℝ) ≤ 4 * μ + 2 := by linarith
  have hden_pos : 0 < 4 * μ + 2 := by linarith
  rw [div_le_iff₀ hden_pos]
  nlinarith [show 0 ≤ c r by dsimp [c]; positivity]


/-! ### Section 5: Asymptotic Upper Bound, Lower Bound, and Main Equivalence -/

lemma log_le_two_mul_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt (le_of_lt hx)] at h
  linarith

lemma log_le_log_add_div (x A : ℝ) (hx : 0 < x) (hA : 0 < A) :
    Real.log x ≤ Real.log A + x / A := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hA)
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt hA)] at h
  linarith

lemma two_sqrt_two_lt_pi : 2 * Real.sqrt 2 < Real.pi := by
  have h : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith [Real.pi_gt_three]

lemma one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [one_div, Real.log_inv] at h
  linarith

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

lemma exp_one_lt_three : Real.exp 1 < 3 := by
  linarith [Real.exp_one_lt_d9]

lemma inv_exp_add_inv_exp_sub_eq (u : ℝ) (hu : 0 < u) :
    1 / (Real.exp u + 1) + 1 / (Real.exp u - 1) =
      2 * Real.exp (-u) / (1 - Real.exp (-u) ^ 2) := by
  set q := Real.exp (-u)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have hmul : q * Real.exp u = 1 := by
    dsimp [q]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hne1 : Real.exp u + 1 ≠ 0 := by linarith
  have hne2 : Real.exp u - 1 ≠ 0 := by linarith
  have hne3 : 1 - q ^ 2 ≠ 0 := by nlinarith
  field_simp [hne1, hne2, hne3]
  have hq2 : q ^ 2 * Real.exp u ^ 2 = 1 := by
    calc q ^ 2 * Real.exp u ^ 2 = (q * Real.exp u) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hmul]
      _ = 1 := by norm_num
  nlinarith [hmul, hq2]

lemma odd_exp_partial_sum_eq (u : ℝ) (hu : 0 < u) (R : ℕ) :
    2 * ∑ r ∈ Finset.range R, Real.exp (-((2 * r + 1 : ℕ) : ℝ) * u) =
      2 * Real.exp (-u) * (1 - (Real.exp (-u) ^ 2) ^ R) / (1 - Real.exp (-u) ^ 2) := by
  set q := Real.exp (-u)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hne : 1 - q ^ 2 ≠ 0 := by nlinarith
  have hterm : ∀ r : ℕ, Real.exp (-((2 * r + 1 : ℕ) : ℝ) * u) = q * (q ^ 2) ^ r := by
    intro r
    dsimp [q]
    rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hgeom := geom_sum_mul (q ^ 2) R
  have hgeom' : (∑ r ∈ Finset.range R, (q ^ 2) ^ r) * (1 - q ^ 2) = 1 - (q ^ 2) ^ R := by linarith
  rw [eq_div_iff hne]
  nlinarith [hgeom']

lemma inv_exp_add_inv_exp_sub_ge (u : ℝ) (hu : 0 < u) (R : ℕ) :
    2 * ∑ r ∈ Finset.range R, Real.exp (-((2 * r + 1 : ℕ) : ℝ) * u) ≤
      1 / (Real.exp u + 1) + 1 / (Real.exp u - 1) := by
  rw [odd_exp_partial_sum_eq u hu R, inv_exp_add_inv_exp_sub_eq u hu]
  set q := Real.exp (-u)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 - q ^ 2 := by nlinarith
  apply div_le_div_of_nonneg_right _ (le_of_lt hden)
  have hpow : 0 ≤ (q ^ 2) ^ R := by positivity
  nlinarith

lemma tendsto_odd_exp_sum (u : ℝ) (hu : 0 < u) :
    Tendsto (fun R : ℕ => 2 * ∑ r ∈ Finset.range R, Real.exp (-((2 * r + 1 : ℕ) : ℝ) * u))
      atTop (nhds (1 / (Real.exp u + 1) + 1 / (Real.exp u - 1))) := by
  rw [inv_exp_add_inv_exp_sub_eq u hu]
  have hq0 : 0 ≤ Real.exp (-u) ^ 2 := sq_nonneg _
  have hq1 : Real.exp (-u) ^ 2 < 1 := by
    have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h0 : 0 < Real.exp (-u) := Real.exp_pos _
    nlinarith
  have hpow : Tendsto (fun R : ℕ => (Real.exp (-u) ^ 2) ^ R) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hlim : Tendsto (fun R : ℕ =>
      2 * Real.exp (-u) * (1 - (Real.exp (-u) ^ 2) ^ R) / (1 - Real.exp (-u) ^ 2))
      atTop (nhds (2 * Real.exp (-u) * (1 - 0) / (1 - Real.exp (-u) ^ 2))) :=
    ((tendsto_const_nhds.sub hpow).const_mul _).div_const _
  simp only [sub_zero, mul_one] at hlim
  exact hlim.congr (fun R => (odd_exp_partial_sum_eq u hu R).symm)

lemma sum_mul_divisors_odd_exp_le (M : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((Nat.divisors m).card : ℝ) *
        (1 / (Real.exp ((m : ℝ) * t) + 1) + 1 / (Real.exp ((m : ℝ) * t) - 1)) ≤
      (Real.pi ^ 2 / (4 * t ^ 2)) * (Real.log (1 / t) + 3) := by
  have hterm_tendsto : ∀ m ∈ Finset.Icc 1 M,
      Tendsto (fun R : ℕ =>
        (m : ℝ) * ((Nat.divisors m).card : ℝ) *
          (2 * ∑ r ∈ Finset.range R, Real.exp (-((2 * r + 1 : ℕ) : ℝ) * ((m : ℝ) * t))))
        atTop
        (nhds ((m : ℝ) * ((Nat.divisors m).card : ℝ) *
          (1 / (Real.exp ((m : ℝ) * t) + 1) + 1 / (Real.exp ((m : ℝ) * t) - 1)))) := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact (tendsto_odd_exp_sum ((m : ℝ) * t) (by positivity)).const_mul _
  have hsum_tendsto := tendsto_finset_sum (Finset.Icc 1 M) hterm_tendsto
  refine le_of_tendsto hsum_tendsto (Filter.Eventually.of_forall (fun R => ?_))
  have hswap : ∑ m ∈ Finset.Icc 1 M,
        (m : ℝ) * ((Nat.divisors m).card : ℝ) *
          (2 * ∑ r ∈ Finset.range R, Real.exp (-((2 * r + 1 : ℕ) : ℝ) * ((m : ℝ) * t))) =
      2 * ∑ r ∈ Finset.range R,
        ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((Nat.divisors m).card : ℝ) *
          Real.exp (-(m : ℝ) * (((2 * r + 1 : ℕ) : ℝ) * t)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun m _ => ?_))
    have hexp : -((2 * r + 1 : ℕ) : ℝ) * ((m : ℝ) * t) = -(m : ℝ) * (((2 * r + 1 : ℕ) : ℝ) * t) := by ring
    rw [hexp]; ring
  rw [hswap]
  have hterm_le : ∀ r ∈ Finset.range R,
      ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((Nat.divisors m).card : ℝ) *
          Real.exp (-(m : ℝ) * (((2 * r + 1 : ℕ) : ℝ) * t)) ≤
        (1 / ((2 * r + 1 : ℕ) : ℝ) ^ 2) * ((Real.log (1 / t) + 3) / t ^ 2) := by
    intro r _
    set s := ((2 * r + 1 : ℕ) : ℝ) * t
    have hs : 0 < s := by positivity
    have hst : t ≤ s := by
      have h1 : (1 : ℝ) ≤ (2 * r + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * r + 1)
      dsimp [s]; nlinarith
    have hlog1 : 2 + Real.log (1 + 1 / s) ≤ Real.log (1 / t) + 3 := by
      have h1 : 1 + 1 / s ≤ 2 / t := by
        have : 1 / s ≤ 1 / t := div_le_div_of_nonneg_left zero_le_one ht hst
        have : (1 : ℝ) ≤ 1 / t := by rw [one_le_div ht]; exact ht1
        linarith [show 2 / t = 1 / t + 1 / t by ring]
      have h2 : Real.log (1 + 1 / s) ≤ Real.log (2 / t) :=
        Real.log_le_log (by positivity) h1
      have h3 : Real.log (2 / t) = Real.log 2 + Real.log (1 / t) := by
        rw [show 2 / t = 2 * (1 / t) by ring, Real.log_mul two_ne_zero (ne_of_gt (div_pos one_pos ht))]
      linarith [log_two_le_one]
    calc ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((Nat.divisors m).card : ℝ) * Real.exp (-(m : ℝ) * s)
        ≤ (2 + Real.log (1 + 1 / s)) / s ^ 2 := sum_mul_divisors_exp_le M s hs
      _ ≤ (Real.log (1 / t) + 3) / s ^ 2 := div_le_div_of_nonneg_right hlog1 (sq_nonneg s)
      _ = (1 / ((2 * r + 1 : ℕ) : ℝ) ^ 2) * ((Real.log (1 / t) + 3) / t ^ 2) := by
          dsimp [s]; ring
  calc 2 * ∑ r ∈ Finset.range R,
        ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((Nat.divisors m).card : ℝ) *
          Real.exp (-(m : ℝ) * (((2 * r + 1 : ℕ) : ℝ) * t))
      ≤ 2 * ∑ r ∈ Finset.range R,
          (1 / ((2 * r + 1 : ℕ) : ℝ) ^ 2) * ((Real.log (1 / t) + 3) / t ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by norm_num)
    _ = 2 * (∑ r ∈ Finset.range R, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 2) *
          ((Real.log (1 / t) + 3) / t ^ 2) := by rw [← Finset.sum_mul]; ring
    _ ≤ 2 * (Real.pi ^ 2 / 8) * ((Real.log (1 / t) + 3) / t ^ 2) := by
        have hlogt : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [one_le_div ht]; exact ht1)
        have hfac : 0 ≤ (Real.log (1 / t) + 3) / t ^ 2 := by positivity
        have hsq := sum_odd_inv_sq_le R
        nlinarith
    _ = (Real.pi ^ 2 / (4 * t ^ 2)) * (Real.log (1 / t) + 3) := by ring

lemma sum_mul_inv_exp_add_one_le (M : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) / (Real.exp ((m : ℝ) * t) + 1) ≤ 3 / t ^ 2 := by
  set q := Real.exp (-t)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      (m : ℝ) / (Real.exp ((m : ℝ) * t) + 1) ≤ (m : ℝ) * q ^ m := by
    intro m _
    have hpow : q ^ m = (Real.exp ((m : ℝ) * t))⁻¹ := by
      dsimp [q]; rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
    rw [hpow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) (Real.exp_pos _) (by linarith)
  calc ∑ m ∈ Finset.Icc 1 M, (m : ℝ) / (Real.exp ((m : ℝ) * t) + 1)
      ≤ ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * q ^ m := Finset.sum_le_sum hterm
    _ = q * (1 - q ^ M - (M : ℝ) * (1 - q) * q ^ M) / (1 - q) ^ 2 :=
        weighted_geom_sum_Icc q (ne_of_lt hq1) M
    _ ≤ q / (1 - q) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        have h1 : 0 ≤ q ^ M := pow_nonneg (le_of_lt hq0) M
        have h2 : 0 ≤ (M : ℝ) * (1 - q) * q ^ M := by positivity
        nlinarith
    _ = Real.exp t / (Real.exp t - 1) ^ 2 := by
        have hne1 : 1 - q ≠ 0 := by linarith
        have hne2 : Real.exp t - 1 ≠ 0 := by linarith [Real.add_one_le_exp t]
        have hmul1 : q * (Real.exp t - 1) = 1 - q := by
          dsimp [q]; rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        have hmul2 : q * Real.exp t = 1 := by
          dsimp [q]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        field_simp [hne1, hne2]
        nlinarith [hmul1, hmul2]
    _ ≤ 3 / t ^ 2 := by
        have hexp_le : Real.exp t ≤ 3 :=
          le_trans (Real.exp_le_exp.mpr ht1) (le_of_lt exp_one_lt_three)
        have hden : t ^ 2 ≤ (Real.exp t - 1) ^ 2 := by
          have : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
          nlinarith
        exact div_le_div₀ (by norm_num) hexp_le (sq_pos_of_pos ht) hden

lemma upper_bound_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (OMA.S_oeis_a301554.a n : ℝ) /
        (Real.pi * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)) ≤ 1 + ε := by
  set N0 : ℕ := max 64 (Nat.ceil (Real.exp (2 / ε)))
  filter_upwards [Filter.eventually_ge_atTop N0] with n hn
  have hn64 : 64 ≤ n := le_trans (le_max_left _ _) hn
  have hn_exp : Real.exp (2 / ε) ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
      linarith [exp_one_lt_three]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) this
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hlogn_ge_eps : 2 / ε ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp (2 / ε)]
    exact Real.log_le_log (Real.exp_pos _) hn_exp
  set g := Real.pi * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)
  have hg_pos : 0 < g := by
    dsimp [g]; have := Real.pi_pos; positivity
  set t := (Real.pi / (2 * Real.sqrt 2)) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  have ht_pos : 0 < t := by
    dsimp [t]; have := Real.pi_pos; positivity
  have ht_le1 : t ≤ 1 := by
    have hsqn : (8 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt hn_pos)]
      have : (64 : ℝ) ≤ n := by exact_mod_cast hn64
      nlinarith
    have hrat : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 4 := by
      have hlog_sq := log_le_two_mul_sqrt (n : ℝ) hn_pos
      have hsq_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn_pos)
      rw [div_le_iff₀ hn_pos]
      nlinarith
    have hsqrt_rat : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith⟩
    have hcoeff : Real.pi / (2 * Real.sqrt 2) ≤ 2 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have h2 : Real.pi < 4 := Real.pi_lt_four
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    dsimp [t]
    nlinarith [Real.sqrt_nonneg (Real.log (n : ℝ) / (n : ℝ))]
  have hnt : (n : ℝ) * t = g / 2 := by
    dsimp [t, g]
    have hsq1 : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) = Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ) :=
      Real.sqrt_div (le_of_lt hlogn_pos) (n : ℝ)
    have hsq2 : Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) =
        Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) / Real.sqrt 2 := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (le_of_lt hn_pos)]
    rw [hsq1, hsq2]
    have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
    have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hsqn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
    field_simp [hsqn_ne, hsq2_ne]
    nlinarith [hsqn_sq]
  have hpi_t : Real.pi ^ 2 / (4 * t) = g / Real.log (n : ℝ) := by
    have hprod : 4 * t * g = Real.pi ^ 2 * Real.log (n : ℝ) := by
      dsimp [t, g]
      have hsq1 : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) = Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ) :=
        Real.sqrt_div (le_of_lt hlogn_pos) (n : ℝ)
      have hsq2 : Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) =
          Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) / Real.sqrt 2 := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (le_of_lt hn_pos)]
      rw [hsq1, hsq2]
      have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
      have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsql_sq : Real.sqrt (Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) :=
        Real.sq_sqrt (le_of_lt hlogn_pos)
      field_simp [hsqn_ne, hsq2_ne]
      nlinarith [hsq2_sq, hsql_sq]
    rw [div_eq_div_iff (by positivity) (ne_of_gt hlogn_pos)]
    linarith
  have hlog_inv_t : Real.log (1 / t) ≤ Real.log (n : ℝ) / 2 := by
    have hinv_le : 1 / t ≤ Real.sqrt (n : ℝ) := by
      have hcoeff : 2 * Real.sqrt 2 / Real.pi ≤ 1 := by
        rw [div_le_one Real.pi_pos]
        exact le_of_lt two_sqrt_two_lt_pi
      have hrat : Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
        apply Real.sqrt_le_sqrt
        exact div_le_self (le_of_lt hn_pos) hlogn_ge1
      have hinv_eq : 1 / t = (2 * Real.sqrt 2 / Real.pi) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
        dsimp [t]
        rw [Real.sqrt_div (le_of_lt hlogn_pos), Real.sqrt_div (le_of_lt hn_pos)]
        have hne1 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        have hne3 : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlogn_pos)
        have hne4 : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
        field_simp [hne1, hne2, hne3, hne4]
      rw [hinv_eq]
      nlinarith [Real.sqrt_nonneg ((n : ℝ) / Real.log (n : ℝ))]
    calc Real.log (1 / t) ≤ Real.log (Real.sqrt (n : ℝ)) :=
          Real.log_le_log (div_pos one_pos ht_pos) hinv_le
      _ = Real.log (n : ℝ) / 2 := Real.log_sqrt (le_of_lt hn_pos)
  have hmain := log_a_le n ht_pos ht_le1
  rw [hnt, hpi_t] at hmain
  have hdiv : Real.log (OMA.S_oeis_a301554.a n : ℝ) / g ≤ 1 + 2 / Real.log (n : ℝ) := by
    rw [div_le_iff₀ hg_pos]
    have hstep : g / 2 + g / Real.log (n : ℝ) * (Real.log (1 / t) + 2) ≤
        g / 2 + g / Real.log (n : ℝ) * (Real.log (n : ℝ) / 2 + 2) := by
      have : 0 ≤ g / Real.log (n : ℝ) := by positivity
      nlinarith
    have heq : g / 2 + g / Real.log (n : ℝ) * (Real.log (n : ℝ) / 2 + 2) =
        (1 + 2 / Real.log (n : ℝ)) * g := by
      field_simp [ne_of_gt hlogn_pos]; ring
    linarith
  have heps : 2 / Real.log (n : ℝ) ≤ ε := by
    rw [div_le_iff₀ hlogn_pos]
    rw [div_le_iff₀ hε] at hlogn_ge_eps
    linarith
  linarith

lemma lower_bound_W_le_n (n M : ℕ) (δ t : ℝ)
    (ht_pos : 0 < t) (ht_le1 : t ≤ 1) (hδ_pos : 0 < δ) (hδ_le_20 : δ ≤ 1 / 20)
    (hn_pos : (0 : ℝ) < n) (hlogn_pos : 0 < Real.log (n : ℝ))
    (hpi_t2 : Real.pi ^ 2 / (4 * t ^ 2) = 2 * (1 - δ) ^ 2 * ((n : ℝ) / Real.log (n : ℝ)))
    (hlog_inv_t_le : Real.log (1 / t) ≤ Real.log (n : ℝ) / 2)
    (h9log : 9 / Real.log (n : ℝ) ≤ δ) :
    ∑ m ∈ Finset.Icc 1 M, m *
      (Nat.floor (((expPrime n m : ℝ) + 1) * Real.exp (-(m : ℝ) * t) / (1 + Real.exp (-(m : ℝ) * t))) +
       Nat.floor ((((Nat.divisors m).card : ℝ) - 1) * Real.exp (-(m : ℝ) * t) / (1 - Real.exp (-(m : ℝ) * t)))) ≤ n := by
  let z : ℕ → ℝ := fun m => Real.exp (-(m : ℝ) * t)
  let k : ℕ → ℕ := fun m => Nat.floor (((expPrime n m : ℝ) + 1) * z m / (1 + z m))
  let r : ℕ → ℕ := fun m => Nat.floor ((((Nat.divisors m).card : ℝ) - 1) * z m / (1 - z m))
  have hz_bounds : ∀ m ∈ Finset.Icc 1 M, 0 < z m ∧ z m < 1 := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith only [hm1, ht_pos])⟩
  change ∑ m ∈ Finset.Icc 1 M, m * (k m + r m) ≤ n
  set W := ∑ m ∈ Finset.Icc 1 M, m * (k m + r m)
  have hW_cast : (W : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((Nat.divisors m).card : ℝ) *
          (1 / (Real.exp ((m : ℝ) * t) + 1) + 1 / (Real.exp ((m : ℝ) * t) - 1)) +
        ∑ m ∈ Finset.Icc 1 M, (m : ℝ) / (Real.exp ((m : ℝ) * t) + 1) := by
    dsimp [W]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hzm := hz_bounds m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hd1 : (1 : ℝ) ≤ (Nat.divisors m).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)⟩
    have hep_le : (expPrime n m : ℝ) ≤ ((Nat.divisors m).card : ℝ) := by
      exact_mod_cast Nat.sub_le _ _
    have hz_add : z m / (1 + z m) = 1 / (Real.exp ((m : ℝ) * t) + 1) := by
      have hmul : z m * Real.exp ((m : ℝ) * t) = 1 := by
        dsimp [z]; rw [← Real.exp_add]; simp
      have hne1 : 1 + z m ≠ 0 := by linarith [hzm.1]
      have hne2 : Real.exp ((m : ℝ) * t) + 1 ≠ 0 := by positivity
      field_simp [hne1, hne2]; linarith
    have hz_sub : z m / (1 - z m) = 1 / (Real.exp ((m : ℝ) * t) - 1) := by
      have hmul : z m * Real.exp ((m : ℝ) * t) = 1 := by
        dsimp [z]; rw [← Real.exp_add]; simp
      have hne1 : 1 - z m ≠ 0 := by linarith [hzm.2]
      have hne2 : Real.exp ((m : ℝ) * t) - 1 ≠ 0 := by
        have : 1 < Real.exp ((m : ℝ) * t) := Real.one_lt_exp_iff.mpr (by nlinarith only [hm1, ht_pos])
        linarith
      field_simp [hne1, hne2]; linarith
    have hk_bd : (k m : ℝ) ≤ (((Nat.divisors m).card : ℝ) + 1) / (Real.exp ((m : ℝ) * t) + 1) := by
      calc (k m : ℝ) ≤ ((expPrime n m : ℝ) + 1) * z m / (1 + z m) :=
            Nat.floor_le (by have := hzm.1; positivity)
        _ = ((expPrime n m : ℝ) + 1) * (z m / (1 + z m)) := by ring
        _ = ((expPrime n m : ℝ) + 1) * (1 / (Real.exp ((m : ℝ) * t) + 1)) := by rw [hz_add]
        _ ≤ (((Nat.divisors m).card : ℝ) + 1) * (1 / (Real.exp ((m : ℝ) * t) + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (((Nat.divisors m).card : ℝ) + 1) / (Real.exp ((m : ℝ) * t) + 1) := by ring
    have hr_bd : (r m : ℝ) ≤ ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1) := by
      have hnn : 0 ≤ (((Nat.divisors m).card : ℝ) - 1) * z m / (1 - z m) :=
        div_nonneg (mul_nonneg (by linarith) (le_of_lt hzm.1)) (by linarith [hzm.2])
      calc (r m : ℝ) ≤ (((Nat.divisors m).card : ℝ) - 1) * z m / (1 - z m) := Nat.floor_le hnn
        _ = (((Nat.divisors m).card : ℝ) - 1) * (1 / (Real.exp ((m : ℝ) * t) - 1)) := by
            rw [mul_div_assoc, hz_sub]
        _ ≤ ((Nat.divisors m).card : ℝ) * (1 / (Real.exp ((m : ℝ) * t) - 1)) := by
            have hden : 0 < Real.exp ((m : ℝ) * t) - 1 := by
              have : 1 < Real.exp ((m : ℝ) * t) := Real.one_lt_exp_iff.mpr (by nlinarith only [hm1, ht_pos])
              linarith
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1) := by ring
    have hsum_kr : (k m : ℝ) + (r m : ℝ) ≤
        ((Nat.divisors m).card : ℝ) *
          (1 / (Real.exp ((m : ℝ) * t) + 1) + 1 / (Real.exp ((m : ℝ) * t) - 1)) +
        1 / (Real.exp ((m : ℝ) * t) + 1) := by
      have h1 : (((Nat.divisors m).card : ℝ) + 1) / (Real.exp ((m : ℝ) * t) + 1) =
          ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) + 1) +
          1 / (Real.exp ((m : ℝ) * t) + 1) := by ring
      have h2 : ((Nat.divisors m).card : ℝ) *
          (1 / (Real.exp ((m : ℝ) * t) + 1) + 1 / (Real.exp ((m : ℝ) * t) - 1)) =
          ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) + 1) +
          ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_kr (by linarith only [hm1] : (0 : ℝ) ≤ m)
    have heq : (m : ℝ) * (((Nat.divisors m).card : ℝ) *
          (1 / (Real.exp ((m : ℝ) * t) + 1) + 1 / (Real.exp ((m : ℝ) * t) - 1)) +
          1 / (Real.exp ((m : ℝ) * t) + 1)) =
        (m : ℝ) * ((Nat.divisors m).card : ℝ) *
          (1 / (Real.exp ((m : ℝ) * t) + 1) + 1 / (Real.exp ((m : ℝ) * t) - 1)) +
        (m : ℝ) / (Real.exp ((m : ℝ) * t) + 1) := by ring
    linarith only [hmul, heq]
  have hW_real : (W : ℝ) ≤ (n : ℝ) := by
    have h1 := sum_mul_divisors_odd_exp_le M ht_pos ht_le1
    have h2 := sum_mul_inv_exp_add_one_le M ht_pos ht_le1
    have hinv_t2 : 1 / t ^ 2 ≤ (n : ℝ) / Real.log (n : ℝ) := by
      have hpi8 : (8 : ℝ) ≤ Real.pi ^ 2 := by have h3 := Real.pi_gt_three; nlinarith only [h3]
      have h3 : 2 * (1 - δ) ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) = (Real.pi ^ 2 / 4) * (1 / t ^ 2) := by
        rw [← hpi_t2]; ring
      have h4 : (2 : ℝ) * (1 / t ^ 2) ≤ (Real.pi ^ 2 / 4) * (1 / t ^ 2) := by
        have ht2nn : 0 ≤ 1 / t ^ 2 := by positivity
        nlinarith only [hpi8, ht2nn]
      have h5 : (1 - δ) ^ 2 ≤ 1 := by nlinarith only [hδ_pos, hδ_le_20]
      have h6 : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := by positivity
      nlinarith only [h3, h4, h5, h6]
    have hbound : (Real.pi ^ 2 / (4 * t ^ 2)) * (Real.log (1 / t) + 3) + 3 / t ^ 2 ≤
        (1 - δ) ^ 2 * (n : ℝ) + 9 * ((n : ℝ) / Real.log (n : ℝ)) := by
      rw [hpi_t2]
      have hfac : 0 ≤ 2 * (1 - δ) ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) := by positivity
      have hstep1 : 2 * (1 - δ) ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) * (Real.log (1 / t) + 3) ≤
          2 * (1 - δ) ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) * (Real.log (n : ℝ) / 2 + 3) :=
        mul_le_mul_of_nonneg_left (by linarith) hfac
      have hstep2 : 2 * (1 - δ) ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) * (Real.log (n : ℝ) / 2 + 3) =
          (1 - δ) ^ 2 * (n : ℝ) + 6 * (1 - δ) ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) := by
        field_simp [ne_of_gt hlogn_pos]; ring
      have h1m2 : (1 - δ) ^ 2 ≤ 1 := by nlinarith only [hδ_pos, hδ_le_20]
      have h6 : 6 * (1 - δ) ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) ≤ 6 * ((n : ℝ) / Real.log (n : ℝ)) := by
        have hnn : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := by positivity
        nlinarith only [h1m2, hnn]
      have h3t : 3 / t ^ 2 ≤ 3 * ((n : ℝ) / Real.log (n : ℝ)) := by
        rw [show 3 / t ^ 2 = 3 * (1 / t ^ 2) by ring]; linarith
      linarith
    have hlast : (1 - δ) ^ 2 * (n : ℝ) + 9 * ((n : ℝ) / Real.log (n : ℝ)) ≤ (n : ℝ) := by
      have : 9 * ((n : ℝ) / Real.log (n : ℝ)) = (9 / Real.log (n : ℝ)) * (n : ℝ) := by ring
      rw [this]
      have hc1 : (1 - δ) ^ 2 + 9 / Real.log (n : ℝ) ≤ 1 := by nlinarith only [h9log, hδ_pos, hδ_le_20]
      nlinarith only [hc1, hn_pos]
    linarith
  exact_mod_cast hW_real

lemma lower_bound_pieceA (n M R : ℕ) (δ t g E_log cR : ℝ)
    (hM_ge2 : 2 ≤ M) (ht_pos : 0 < t) (hδ_pos : 0 < δ) (hδ_le_20 : δ ≤ 1 / 20)
    (h1mδ_pos : 0 < 1 - δ) (hlogn_pos : 0 < Real.log (n : ℝ))
    (hR_sum : (1 - δ) * (Real.pi ^ 2 / 8) ≤ ∑ r ∈ Finset.range R, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 2)
    (hpi_t : Real.pi ^ 2 / (4 * t) = (1 - δ) * g / Real.log (n : ℝ))
    (hMt_ge : 6 / δ + 1 ≤ (M : ℝ) * t)
    (hlog_inv_t_ge : Real.log (n : ℝ) / 2 - Real.log (Real.log (n : ℝ)) / 2 - 1 ≤ Real.log (1 / t))
    (hE_log_def : E_log = Real.log (Real.log (n : ℝ)) / 2 + cR)
    (hcR_def : cR = 3 + Real.log ((2 * R : ℕ) : ℝ))
    (hE_log_half : E_log ≤ Real.log (n : ℝ) / 2) :
    (1 - δ) ^ 3 * g * (1 / 2 - E_log / Real.log (n : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) *
        Real.log ((1 + Real.exp (-(m : ℝ) * t)) / (1 - Real.exp (-(m : ℝ) * t))) := by
  let z : ℕ → ℝ := fun m => Real.exp (-(m : ℝ) * t)
  have hz_bounds : ∀ m ∈ Finset.Icc 1 M, 0 < z m ∧ z m < 1 := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith only [hm1, ht_pos])⟩
  change (1 - δ) ^ 3 * g * (1 / 2 - E_log / Real.log (n : ℝ)) ≤
    ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * Real.log ((1 + z m) / (1 - z m))
  have h1 : 2 * ∑ r0 ∈ Finset.range R, (1 / ((2 * r0 + 1 : ℕ) : ℝ)) *
        ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) *
          Real.exp (-(m : ℝ) * (((2 * r0 + 1 : ℕ) : ℝ) * t)) ≤
      ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * Real.log ((1 + z m) / (1 - z m)) := by
    have hswap : 2 * ∑ r0 ∈ Finset.range R, (1 / ((2 * r0 + 1 : ℕ) : ℝ)) *
          ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) *
            Real.exp (-(m : ℝ) * (((2 * r0 + 1 : ℕ) : ℝ) * t)) =
        ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) *
          (2 * ∑ r0 ∈ Finset.range R, (z m) ^ (2 * r0 + 1) / (2 * r0 + 1 : ℝ)) := by
      symm
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r0 _ => Finset.sum_congr rfl (fun m _ => ?_))
      dsimp [z]
      rw [← Real.exp_nat_mul]
      have : ((2 * r0 + 1 : ℕ) : ℝ) * (-(m : ℝ) * t) = -(m : ℝ) * (((2 * r0 + 1 : ℕ) : ℝ) * t) := by ring
      rw [this]; push_cast; ring
    rw [hswap]
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hzm := hz_bounds m hm
    exact mul_le_mul_of_nonneg_left (log_one_add_div_one_sub_bounds (z m) hzm.1 hzm.2 R).1 (Nat.cast_nonneg _)
  have h2 : ∀ r0 ∈ Finset.range R,
      (1 - δ) * ((1 / ((2 * r0 + 1 : ℕ) : ℝ) ^ 2) * ((Real.log (n : ℝ) / 2 - E_log) / t)) ≤
      (1 / ((2 * r0 + 1 : ℕ) : ℝ)) *
        ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) *
          Real.exp (-(m : ℝ) * (((2 * r0 + 1 : ℕ) : ℝ) * t)) := by
    intro r0 hr0
    set s := ((2 * r0 + 1 : ℕ) : ℝ) * t
    have hs : 0 < s := by positivity
    have hr0_ge1 : (1 : ℝ) ≤ (2 * r0 + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * r0 + 1)
    have hMs_ge : 6 / δ ≤ (M : ℝ) * s := by
      have hposMt : 0 ≤ (M : ℝ) * t := by positivity
      rw [show (M : ℝ) * s = ((M : ℝ) * t) * ((2 * r0 + 1 : ℕ) : ℝ) by dsimp [s]; ring]
      nlinarith only [hMt_ge, hr0_ge1, hposMt]
    have hexp_le : Real.exp (-((M : ℝ) / 2) * s) ≤ δ := by
      have hu : 3 / δ ≤ ((M : ℝ) / 2) * s := by
        linarith only [hMs_ge, show (3 : ℝ) / δ = (6 / δ) / 2 by ring,
          show ((M : ℝ) / 2) * s = ((M : ℝ) * s) / 2 by ring]
      have hu_pos : 0 < ((M : ℝ) / 2) * s := by positivity
      have h3 : Real.exp (-((M : ℝ) / 2) * s) ≤ 1 / (((M : ℝ) / 2) * s) := by
        rw [show -((M : ℝ) / 2) * s = -(((M : ℝ) / 2) * s) by ring, Real.exp_neg, one_div]
        exact inv_anti₀ hu_pos (by linarith [Real.add_one_le_exp (((M : ℝ) / 2) * s)])
      have h4 : 1 / (((M : ℝ) / 2) * s) ≤ δ / 3 := by
        rw [div_le_iff₀ hu_pos]
        have hd3 : 3 / δ * δ = 3 := by field_simp [ne_of_gt hδ_pos]
        nlinarith only [hu, hδ_pos, hd3]
      linarith
    have h1me_ge : 1 - δ ≤ 1 - Real.exp (-((M : ℝ) / 2) * s) := by linarith
    have hlog_1me : -1 ≤ Real.log (1 - Real.exp (-((M : ℝ) / 2) * s)) := by
      have hhalf : (1 / 2 : ℝ) ≤ 1 - Real.exp (-((M : ℝ) / 2) * s) := by linarith
      have := Real.log_le_log (by norm_num) hhalf
      rw [one_div, Real.log_inv] at this
      linarith [log_two_le_one]
    have hlog_s : Real.log (n : ℝ) / 2 - E_log ≤ Real.log (1 / s) + Real.log (1 - Real.exp (-((M : ℝ) / 2) * s)) := by
      have hlogs_eq : Real.log (1 / s) = Real.log (1 / t) - Real.log ((2 * r0 + 1 : ℕ) : ℝ) := by
        dsimp [s]
        rw [show 1 / (((2 * r0 + 1 : ℕ) : ℝ) * t) = (1 / t) / ((2 * r0 + 1 : ℕ) : ℝ) by ring,
          Real.log_div (ne_of_gt (div_pos one_pos ht_pos)) (by positivity)]
      have hr_le : Real.log ((2 * r0 + 1 : ℕ) : ℝ) ≤ Real.log ((2 * R : ℕ) : ℝ) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast (show 2 * r0 + 1 ≤ 2 * R by have := Finset.mem_range.mp hr0; omega)
      rw [hE_log_def, hcR_def]
      linarith
    have hge := sum_divisors_exp_ge M hM_ge2 s hs
    have hnum_nn : 0 ≤ (Real.log (n : ℝ) / 2 - E_log) / s := div_nonneg (by linarith) (le_of_lt hs)
    have hstep : (1 - δ) * ((Real.log (n : ℝ) / 2 - E_log) / s) ≤
        (1 - Real.exp (-((M : ℝ) / 2) * s)) *
          ((Real.log (1 / s) + Real.log (1 - Real.exp (-((M : ℝ) / 2) * s))) / s) :=
      mul_le_mul h1me_ge (div_le_div_of_nonneg_right hlog_s (le_of_lt hs)) hnum_nn (by linarith)
    have hstep2 : (1 - δ) * ((Real.log (n : ℝ) / 2 - E_log) / s) ≤
        ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * Real.exp (-(m : ℝ) * s) :=
      le_trans hstep hge
    have hmul := mul_le_mul_of_nonneg_left hstep2 (show 0 ≤ 1 / ((2 * r0 + 1 : ℕ) : ℝ) by positivity)
    have heq : 1 / ((2 * r0 + 1 : ℕ) : ℝ) * ((1 - δ) * ((Real.log (n : ℝ) / 2 - E_log) / s)) =
        (1 - δ) * ((1 / ((2 * r0 + 1 : ℕ) : ℝ) ^ 2) * ((Real.log (n : ℝ) / 2 - E_log) / t)) := by
      dsimp [s]; ring
    linarith
  have hsum2 := Finset.sum_le_sum h2
  have hfac : ∑ r0 ∈ Finset.range R,
        (1 - δ) * ((1 / ((2 * r0 + 1 : ℕ) : ℝ) ^ 2) * ((Real.log (n : ℝ) / 2 - E_log) / t)) =
      (1 - δ) * (∑ r0 ∈ Finset.range R, (1 : ℝ) / ((2 * r0 + 1 : ℕ) : ℝ) ^ 2) *
        ((Real.log (n : ℝ) / 2 - E_log) / t) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [hfac] at hsum2
  have hnum_nn : 0 ≤ (Real.log (n : ℝ) / 2 - E_log) / t := div_nonneg (by linarith) (le_of_lt ht_pos)
  have hstep3 : 2 * ((1 - δ) * ((1 - δ) * (Real.pi ^ 2 / 8)) * ((Real.log (n : ℝ) / 2 - E_log) / t)) ≤
      2 * ((1 - δ) * (∑ r0 ∈ Finset.range R, (1 : ℝ) / ((2 * r0 + 1 : ℕ) : ℝ) ^ 2) *
        ((Real.log (n : ℝ) / 2 - E_log) / t)) := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_sum (le_of_lt h1mδ_pos)) hnum_nn
    linarith
  have heq3 : 2 * ((1 - δ) * ((1 - δ) * (Real.pi ^ 2 / 8)) * ((Real.log (n : ℝ) / 2 - E_log) / t)) =
      (1 - δ) ^ 3 * g * (1 / 2 - E_log / Real.log (n : ℝ)) := by
    have : 2 * ((1 - δ) * ((1 - δ) * (Real.pi ^ 2 / 8)) * ((Real.log (n : ℝ) / 2 - E_log) / t)) =
        (1 - δ) ^ 2 * (Real.pi ^ 2 / (4 * t)) * (Real.log (n : ℝ) / 2 - E_log) := by ring
    rw [this, hpi_t]
    field_simp [ne_of_gt hlogn_pos]
  linarith

lemma lower_bound_pieceB (n M R : ℕ) (δ C₀ t g E_log cR : ℝ)
    (hM_ge2 : 2 ≤ M) (ht_pos : 0 < t) (hδ_pos : 0 < δ) (hδ_le_20 : δ ≤ 1 / 20)
    (h1mδ_pos : 0 < 1 - δ) (hC₀_pos : 0 < C₀) (hlogn_pos : 0 < Real.log (n : ℝ))
    (hR_sum : (1 - δ) * (Real.pi ^ 2 / 8) ≤ ∑ r ∈ Finset.range R, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 2)
    (hpi_t : Real.pi ^ 2 / (4 * t) = (1 - δ) * g / Real.log (n : ℝ))
    (hM_le_real : (M : ℝ) ≤ C₀ / t) (hMt_ge : 6 / δ + 1 ≤ (M : ℝ) * t) (hMt_ge12 : 12 ≤ (M : ℝ) * t)
    (hlog_inv_t_ge : Real.log (n : ℝ) / 2 - Real.log (Real.log (n : ℝ)) / 2 - 1 ≤ Real.log (1 / t))
    (hE_log_def : E_log = Real.log (Real.log (n : ℝ)) / 2 + cR)
    (hcR_def : cR = 3 + Real.log ((2 * R : ℕ) : ℝ))
    (hE_log_half : E_log ≤ Real.log (n : ℝ) / 2) :
    (1 - δ) ^ 3 * g * (1 / 2 - E_log / Real.log (n : ℝ)) - (C₀ + 3 * C₀ ^ 2) / t ≤
      ((∑ m ∈ Finset.Icc 1 M, m *
        (Nat.floor (((expPrime n m : ℝ) + 1) * Real.exp (-(m : ℝ) * t) / (1 + Real.exp (-(m : ℝ) * t))) +
         Nat.floor ((((Nat.divisors m).card : ℝ) - 1) * Real.exp (-(m : ℝ) * t) / (1 - Real.exp (-(m : ℝ) * t)))) : ℕ) : ℝ) * t := by
  let z : ℕ → ℝ := fun m => Real.exp (-(m : ℝ) * t)
  let k : ℕ → ℕ := fun m => Nat.floor (((expPrime n m : ℝ) + 1) * z m / (1 + z m))
  let r : ℕ → ℕ := fun m => Nat.floor ((((Nat.divisors m).card : ℝ) - 1) * z m / (1 - z m))
  have hz_bounds : ∀ m ∈ Finset.Icc 1 M, 0 < z m ∧ z m < 1 := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith only [hm1, ht_pos])⟩
  change (1 - δ) ^ 3 * g * (1 / 2 - E_log / Real.log (n : ℝ)) - (C₀ + 3 * C₀ ^ 2) / t ≤
    ((∑ m ∈ Finset.Icc 1 M, m * (k m + r m) : ℕ) : ℝ) * t
  set W := ∑ m ∈ Finset.Icc 1 M, m * (k m + r m)
  have hW_ge : ∑ m ∈ Finset.Icc 1 M,
        ((m : ℝ) * ((Nat.divisors m).card : ℝ) *
          (1 / (Real.exp ((m : ℝ) * t) + 1) + 1 / (Real.exp ((m : ℝ) * t) - 1)) -
          1 / t - 3 * (m : ℝ)) ≤ (W : ℝ) := by
    dsimp [W]
    push_cast
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hzm := hz_bounds m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hd1 : 1 ≤ (Nat.divisors m).card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)⟩
    have hz_add : z m / (1 + z m) = 1 / (Real.exp ((m : ℝ) * t) + 1) := by
      have hmul : z m * Real.exp ((m : ℝ) * t) = 1 := by
        dsimp [z]; rw [← Real.exp_add]; simp
      have hne1 : 1 + z m ≠ 0 := by linarith [hzm.1]
      have hne2 : Real.exp ((m : ℝ) * t) + 1 ≠ 0 := by positivity
      field_simp [hne1, hne2]; linarith
    have hz_sub : z m / (1 - z m) = 1 / (Real.exp ((m : ℝ) * t) - 1) := by
      have hmul : z m * Real.exp ((m : ℝ) * t) = 1 := by
        dsimp [z]; rw [← Real.exp_add]; simp
      have hne1 : 1 - z m ≠ 0 := by linarith [hzm.2]
      have hne2 : Real.exp ((m : ℝ) * t) - 1 ≠ 0 := by
        have : 1 < Real.exp ((m : ℝ) * t) := Real.one_lt_exp_iff.mpr (by nlinarith only [hm1, ht_pos])
        linarith
      field_simp [hne1, hne2]; linarith
    have hk_ge : ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) + 1) - 2 ≤ (k m : ℝ) := by
      have hfl := Nat.lt_floor_add_one (((expPrime n m : ℝ) + 1) * z m / (1 + z m))
      have hep_ge : ((Nat.divisors m).card : ℝ) ≤ (expPrime n m : ℝ) + 1 := by
        have : (Nat.divisors m).card ≤ expPrime n m + 1 := by
          dsimp [expPrime]; split_ifs <;> omega
        exact_mod_cast this
      have h1 : ((Nat.divisors m).card : ℝ) * (1 / (Real.exp ((m : ℝ) * t) + 1)) ≤
          ((expPrime n m : ℝ) + 1) * z m / (1 + z m) := by
        rw [mul_div_assoc, hz_add]
        exact mul_le_mul_of_nonneg_right hep_ge (by positivity)
      have h2 : ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) + 1) =
          ((Nat.divisors m).card : ℝ) * (1 / (Real.exp ((m : ℝ) * t) + 1)) := by ring
      linarith
    have hr_ge : ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1) - 1 / ((m : ℝ) * t) - 1 ≤ (r m : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((((Nat.divisors m).card : ℝ) - 1) * z m / (1 - z m))
      have h1 : (((Nat.divisors m).card : ℝ) - 1) * z m / (1 - z m) =
          ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1) - 1 / (Real.exp ((m : ℝ) * t) - 1) := by
        rw [mul_div_assoc, hz_sub]; ring
      have h2 : 1 / (Real.exp ((m : ℝ) * t) - 1) ≤ 1 / ((m : ℝ) * t) := by
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [Real.add_one_le_exp ((m : ℝ) * t)])
      linarith
    have hmul_m : (m : ℝ) * (1 / ((m : ℝ) * t)) = 1 / t := by
      field_simp [show (m : ℝ) ≠ 0 by linarith, ne_of_gt ht_pos]
    have hident : (m : ℝ) * (((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) + 1) +
          ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1)) =
        (m : ℝ) * ((Nat.divisors m).card : ℝ) *
          (1 / (Real.exp ((m : ℝ) * t) + 1) + 1 / (Real.exp ((m : ℝ) * t) - 1)) := by ring
    have hsum_kr : ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) + 1) +
          ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1) - 1 / ((m : ℝ) * t) - 3 ≤
        (k m : ℝ) + (r m : ℝ) := by linarith only [hk_ge, hr_ge]
    have hmul := mul_le_mul_of_nonneg_left hsum_kr (by linarith only [hm1] : (0 : ℝ) ≤ m)
    have hdist : (m : ℝ) * (((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) + 1) +
          ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1) - 1 / ((m : ℝ) * t) - 3) =
        (m : ℝ) * (((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) + 1) +
          ((Nat.divisors m).card : ℝ) / (Real.exp ((m : ℝ) * t) - 1)) -
          (m : ℝ) * (1 / ((m : ℝ) * t)) - 3 * (m : ℝ) := by ring
    linarith only [hmul, hdist, hmul_m, hident]
  have herr_sum : ∑ m ∈ Finset.Icc 1 M, (1 / t + 3 * (m : ℝ)) ≤ (C₀ + 3 * C₀ ^ 2) / t ^ 2 := by
    have h1 : ∑ m ∈ Finset.Icc 1 M, (1 / t + 3 * (m : ℝ)) ≤
        ∑ _m ∈ Finset.Icc 1 M, (1 / t + 3 * (M : ℝ)) := by
      refine Finset.sum_le_sum (fun m hm => ?_)
      have hmM : (m : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.mp hm).2
      linarith
    have hcard : (Finset.Icc 1 M).card = M := by simp
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h1
    have h2 : (M : ℝ) * (1 / t + 3 * (M : ℝ)) ≤ (C₀ / t) * (1 / t + 3 * (C₀ / t)) := by
      have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have hnn : 0 ≤ 1 / t + 3 * (M : ℝ) := by positivity
      nlinarith only [hM_le_real, hMnn, hnn]
    have h3 : (C₀ / t) * (1 / t + 3 * (C₀ / t)) = (C₀ + 3 * C₀ ^ 2) / t ^ 2 := by ring
    linarith
  have hmain_W : 2 * t * ∑ r0 ∈ Finset.range R,
        ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((Nat.divisors m).card : ℝ) *
          Real.exp (-(m : ℝ) * (((2 * r0 + 1 : ℕ) : ℝ) * t)) ≤
      t * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((Nat.divisors m).card : ℝ) *
        (1 / (Real.exp ((m : ℝ) * t) + 1) + 1 / (Real.exp ((m : ℝ) * t) - 1)) := by
    have hswap : 2 * ∑ r0 ∈ Finset.range R,
          ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((Nat.divisors m).card : ℝ) *
            Real.exp (-(m : ℝ) * (((2 * r0 + 1 : ℕ) : ℝ) * t)) =
        ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((Nat.divisors m).card : ℝ) *
          (2 * ∑ r0 ∈ Finset.range R, Real.exp (-((2 * r0 + 1 : ℕ) : ℝ) * ((m : ℝ) * t))) := by
      symm
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r0 _ => Finset.sum_congr rfl (fun m _ => ?_))
      have : -((2 * r0 + 1 : ℕ) : ℝ) * ((m : ℝ) * t) = -(m : ℝ) * (((2 * r0 + 1 : ℕ) : ℝ) * t) := by ring
      rw [this]; ring
    rw [show 2 * t * ∑ r0 ∈ Finset.range R,
          ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((Nat.divisors m).card : ℝ) *
            Real.exp (-(m : ℝ) * (((2 * r0 + 1 : ℕ) : ℝ) * t)) =
        t * (2 * ∑ r0 ∈ Finset.range R,
          ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((Nat.divisors m).card : ℝ) *
            Real.exp (-(m : ℝ) * (((2 * r0 + 1 : ℕ) : ℝ) * t))) by ring]
    rw [hswap]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m hm => ?_)) (le_of_lt ht_pos)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact mul_le_mul_of_nonneg_left (inv_exp_add_inv_exp_sub_ge ((m : ℝ) * t) (by positivity) R) (by positivity)
  have h2 : ∀ r0 ∈ Finset.range R,
      (1 - δ) * ((1 / ((2 * r0 + 1 : ℕ) : ℝ) ^ 2) * ((Real.log (n : ℝ) / 2 - E_log) / t ^ 2)) ≤
      ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((Nat.divisors m).card : ℝ) *
        Real.exp (-(m : ℝ) * (((2 * r0 + 1 : ℕ) : ℝ) * t)) := by
    intro r0 hr0
    set s := ((2 * r0 + 1 : ℕ) : ℝ) * t
    have hs : 0 < s := by positivity
    have hr0_ge1 : (1 : ℝ) ≤ (2 * r0 + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * r0 + 1)
    have hMs_ge12 : 12 ≤ (M : ℝ) * s := by
      have hposMt : 0 ≤ (M : ℝ) * t := by positivity
      rw [show (M : ℝ) * s = ((M : ℝ) * t) * ((2 * r0 + 1 : ℕ) : ℝ) by dsimp [s]; ring]
      nlinarith only [hMt_ge12, hr0_ge1, hposMt]
    have hMs_ge : 6 / δ ≤ (M : ℝ) * s := by
      have hposMt : 0 ≤ (M : ℝ) * t := by positivity
      rw [show (M : ℝ) * s = ((M : ℝ) * t) * ((2 * r0 + 1 : ℕ) : ℝ) by dsimp [s]; ring]
      nlinarith only [hMt_ge, hr0_ge1, hposMt]
    have h6Ms : 6 / ((M : ℝ) * s) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hδ_pos] at hMs_ge
      linarith
    have hexp_le : Real.exp (-((M : ℝ) / 2) * s) ≤ δ := by
      have hu : 3 / δ ≤ ((M : ℝ) / 2) * s := by
        linarith only [hMs_ge, show (3 : ℝ) / δ = (6 / δ) / 2 by ring,
          show ((M : ℝ) / 2) * s = ((M : ℝ) * s) / 2 by ring]
      have hu_pos : 0 < ((M : ℝ) / 2) * s := by positivity
      have h3 : Real.exp (-((M : ℝ) / 2) * s) ≤ 1 / (((M : ℝ) / 2) * s) := by
        rw [show -((M : ℝ) / 2) * s = -(((M : ℝ) / 2) * s) by ring, Real.exp_neg, one_div]
        exact inv_anti₀ hu_pos (by linarith [Real.add_one_le_exp (((M : ℝ) / 2) * s)])
      have h4 : 1 / (((M : ℝ) / 2) * s) ≤ δ / 3 := by
        rw [div_le_iff₀ hu_pos]
        have hd3 : 3 / δ * δ = 3 := by field_simp [ne_of_gt hδ_pos]
        nlinarith only [hu, hδ_pos, hd3]
      linarith
    have hlog_1me : -1 ≤ Real.log (1 - Real.exp (-((M : ℝ) / 2) * s)) := by
      have hhalf : (1 / 2 : ℝ) ≤ 1 - Real.exp (-((M : ℝ) / 2) * s) := by linarith
      have := Real.log_le_log (by norm_num) hhalf
      rw [one_div, Real.log_inv] at this
      linarith [log_two_le_one]
    have hlog_s : Real.log (n : ℝ) / 2 - E_log ≤
        Real.log (1 / s) + Real.log (1 - Real.exp (-((M : ℝ) / 2) * s)) - 1 := by
      have hlogs_eq : Real.log (1 / s) = Real.log (1 / t) - Real.log ((2 * r0 + 1 : ℕ) : ℝ) := by
        dsimp [s]
        rw [show 1 / (((2 * r0 + 1 : ℕ) : ℝ) * t) = (1 / t) / ((2 * r0 + 1 : ℕ) : ℝ) by ring,
          Real.log_div (ne_of_gt (div_pos one_pos ht_pos)) (by positivity)]
      have hr_le : Real.log ((2 * r0 + 1 : ℕ) : ℝ) ≤ Real.log ((2 * R : ℕ) : ℝ) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast (show 2 * r0 + 1 ≤ 2 * R by have := Finset.mem_range.mp hr0; omega)
      rw [hE_log_def, hcR_def]
      linarith
    have hge := sum_mul_divisors_exp_ge M hM_ge2 s hs hMs_ge12
    have hnum_nn : 0 ≤ (Real.log (n : ℝ) / 2 - E_log) / s ^ 2 := div_nonneg (by linarith) (sq_nonneg s)
    have hstep : (1 - δ) * ((Real.log (n : ℝ) / 2 - E_log) / s ^ 2) ≤
        (1 - 6 / ((M : ℝ) * s)) *
          ((Real.log (1 / s) + Real.log (1 - Real.exp (-((M : ℝ) / 2) * s)) - 1) / s ^ 2) :=
      mul_le_mul (by linarith) (div_le_div_of_nonneg_right hlog_s (sq_nonneg s)) hnum_nn (by linarith)
    have heq : (1 - δ) * ((Real.log (n : ℝ) / 2 - E_log) / s ^ 2) =
        (1 - δ) * ((1 / ((2 * r0 + 1 : ℕ) : ℝ) ^ 2) * ((Real.log (n : ℝ) / 2 - E_log) / t ^ 2)) := by
      dsimp [s]; ring
    linarith
  have hsum2 := Finset.sum_le_sum h2
  have hfac : ∑ r0 ∈ Finset.range R,
        (1 - δ) * ((1 / ((2 * r0 + 1 : ℕ) : ℝ) ^ 2) * ((Real.log (n : ℝ) / 2 - E_log) / t ^ 2)) =
      (1 - δ) * (∑ r0 ∈ Finset.range R, (1 : ℝ) / ((2 * r0 + 1 : ℕ) : ℝ) ^ 2) *
        ((Real.log (n : ℝ) / 2 - E_log) / t ^ 2) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [hfac] at hsum2
  have hnum_nn : 0 ≤ (Real.log (n : ℝ) / 2 - E_log) / t ^ 2 := div_nonneg (by linarith) (sq_nonneg t)
  have hstep3 : 2 * t * ((1 - δ) * ((1 - δ) * (Real.pi ^ 2 / 8)) * ((Real.log (n : ℝ) / 2 - E_log) / t ^ 2)) ≤
      2 * t * ((1 - δ) * (∑ r0 ∈ Finset.range R, (1 : ℝ) / ((2 * r0 + 1 : ℕ) : ℝ) ^ 2) *
        ((Real.log (n : ℝ) / 2 - E_log) / t ^ 2)) := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_sum (le_of_lt h1mδ_pos)) hnum_nn
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have heq3 : 2 * t * ((1 - δ) * ((1 - δ) * (Real.pi ^ 2 / 8)) * ((Real.log (n : ℝ) / 2 - E_log) / t ^ 2)) =
      (1 - δ) ^ 3 * g * (1 / 2 - E_log / Real.log (n : ℝ)) := by
    have : 2 * t * ((1 - δ) * ((1 - δ) * (Real.pi ^ 2 / 8)) * ((Real.log (n : ℝ) / 2 - E_log) / t ^ 2)) =
        (1 - δ) ^ 2 * (Real.pi ^ 2 / (4 * t)) * (Real.log (n : ℝ) / 2 - E_log) := by
      field_simp [ne_of_gt ht_pos]; ring
    rw [this, hpi_t]
    field_simp [ne_of_gt hlogn_pos]
  have hW_split : ∑ m ∈ Finset.Icc 1 M,
        ((m : ℝ) * ((Nat.divisors m).card : ℝ) *
          (1 / (Real.exp ((m : ℝ) * t) + 1) + 1 / (Real.exp ((m : ℝ) * t) - 1)) -
          1 / t - 3 * (m : ℝ)) =
      (∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ((Nat.divisors m).card : ℝ) *
        (1 / (Real.exp ((m : ℝ) * t) + 1) + 1 / (Real.exp ((m : ℝ) * t) - 1))) -
      ∑ m ∈ Finset.Icc 1 M, (1 / t + 3 * (m : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hW_split] at hW_ge
  have ht_W := mul_le_mul_of_nonneg_left hW_ge (le_of_lt ht_pos)
  have ht_err : t * ((C₀ + 3 * C₀ ^ 2) / t ^ 2) = (C₀ + 3 * C₀ ^ 2) / t := by
    field_simp [ne_of_gt ht_pos]
  have ht_err2 := mul_le_mul_of_nonneg_left herr_sum (le_of_lt ht_pos)
  have hmul_W := mul_le_mul_of_nonneg_left hsum2 (show 0 ≤ 2 * t by positivity)
  linarith

lemma lower_bound_errors (n M : ℕ) (C₀ t g : ℝ)
    (hn1024 : 1024 ≤ n) (hM_ge2 : 2 ≤ M) (hMn : M ≤ n) (hC₀_pos : 0 < C₀) (ht_pos : 0 < t)
    (hM_le_real : (M : ℝ) ≤ C₀ / t) (hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ))
    (hg_def : g = Real.pi * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2))
    (hinv_t_le_g : 1 / t ≤ g / Real.log (n : ℝ)) :
    let z : ℕ → ℝ := fun m => Real.exp (-(m : ℝ) * t)
    let μ : ℕ → ℝ := fun m => ((Nat.divisors m).card : ℝ) * z m / (1 - z m)
    let pow2Set := (Finset.range (Nat.log 2 n + 1)).image (fun j => 2 ^ j)
    (∑ m ∈ Finset.Icc 1 M, (if m ∈ pow2Set then Real.log (1 + z m) else 0) ≤
        6 * g / Real.sqrt (Real.log (n : ℝ))) ∧
    (∑ m ∈ Finset.Icc 1 M, Real.log ((expPrime n m : ℝ) + 1) ≤
        7 * C₀ * g / Real.sqrt (Real.log (n : ℝ))) ∧
    (∑ m ∈ Finset.Icc 1 M, Real.log (4 * μ m + 2) ≤
        (6 * C₀ + 16) * g / Real.sqrt (Real.log (n : ℝ))) := by
  intro z μ pow2Set
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hsq_logn_ge1 : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt hlogn_pos)]; linarith
  have hsq_logn_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := by linarith
  have hg_pos : 0 < g := by rw [hg_def]; have := Real.pi_pos; positivity
  have hz_bounds : ∀ m ∈ Finset.Icc 1 M, 0 < z m ∧ z m < 1 := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith only [hm1, ht_pos])⟩
  -- Error 1: pow2Set loss
  have hErr1 : ∑ m ∈ Finset.Icc 1 M, (if m ∈ pow2Set then Real.log (1 + z m) else 0) ≤
      6 * g / Real.sqrt (Real.log (n : ℝ)) := by
    have h1 : ∑ m ∈ Finset.Icc 1 M, (if m ∈ pow2Set then Real.log (1 + z m) else 0) ≤
        ∑ m ∈ pow2Set, (1 : ℝ) := by
      calc ∑ m ∈ Finset.Icc 1 M, (if m ∈ pow2Set then Real.log (1 + z m) else 0)
          ≤ ∑ m ∈ Finset.Icc 1 M, (if m ∈ pow2Set then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum (fun m hm => ?_)
            split_ifs
            · have hzm := hz_bounds m hm
              calc Real.log (1 + z m) ≤ Real.log 2 := Real.log_le_log (by linarith [hzm.1]) (by linarith [hzm.2])
                _ ≤ 1 := log_two_le_one
            · exact le_refl 0
        _ = ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m ∈ pow2Set), (1 : ℝ) := by
            rw [Finset.sum_filter]
        _ ≤ ∑ m ∈ pow2Set, (1 : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (Finset.mem_filter.mp hm).2)
              (fun _ _ _ => zero_le_one)
    have hcard : (pow2Set.card : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
      have : pow2Set.card ≤ Nat.log 2 n + 1 := by
        dsimp [pow2Set]
        exact le_trans Finset.card_image_le (by simp)
      exact_mod_cast this
    have hlog2n : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlg := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlg
      nlinarith only [hlg, one_half_le_log_two, Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
    have hsum_le : ∑ m ∈ Finset.Icc 1 M, (if m ∈ pow2Set then Real.log (1 + z m) else 0) ≤
        3 * Real.log (n : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      linarith
    have hg_ge : Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ g := by
      rw [hg_def]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (le_of_lt hn_pos)]
      have hpi_sq2 : (1 : ℝ) ≤ Real.pi / Real.sqrt 2 := by
        rw [one_le_div (Real.sqrt_pos.mpr (by norm_num))]
        have := two_sqrt_two_lt_pi; linarith [Real.sqrt_nonneg 2]
      have : Real.pi * (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) / Real.sqrt 2) =
          (Real.pi / Real.sqrt 2) * (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by ring
      rw [this]
      exact le_mul_of_one_le_left (by positivity) hpi_sq2
    have h3log : 3 * Real.log (n : ℝ) ≤ 6 * g / Real.sqrt (Real.log (n : ℝ)) := by
      rw [le_div_iff₀ hsq_logn_pos]
      have hlog_sq := log_le_two_mul_sqrt (n : ℝ) hn_pos
      have h1 : 3 * Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤
          6 * Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by nlinarith only [hlog_sq, hsq_logn_pos]
      nlinarith only [h1, hg_ge]
    linarith
  -- Error 2: ∑ log(e'_m + 1)
  set A : ℝ := Real.log (n : ℝ) ^ 2
  have hA_pos : 0 < A := sq_pos_of_pos hlogn_pos
  have hlogA : Real.log A = 2 * Real.log (Real.log (n : ℝ)) := by
    dsimp [A]; rw [Real.log_pow]; push_cast; ring
  have hErr2 : ∑ m ∈ Finset.Icc 1 M, Real.log ((expPrime n m : ℝ) + 1) ≤
      7 * C₀ * g / Real.sqrt (Real.log (n : ℝ)) := by
    have h1 : ∑ m ∈ Finset.Icc 1 M, Real.log ((expPrime n m : ℝ) + 1) ≤
        ∑ m ∈ Finset.Icc 1 M, (Real.log A + (((Nat.divisors m).card : ℝ) + 1) / A) := by
      refine Finset.sum_le_sum (fun m _ => ?_)
      have hep : (expPrime n m : ℝ) ≤ ((Nat.divisors m).card : ℝ) := by exact_mod_cast Nat.sub_le _ _
      calc Real.log ((expPrime n m : ℝ) + 1)
          ≤ Real.log (((Nat.divisors m).card : ℝ) + 1) := Real.log_le_log (by positivity) (by linarith)
        _ ≤ Real.log A + (((Nat.divisors m).card : ℝ) + 1) / A :=
            log_le_log_add_div _ A (by positivity) hA_pos
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      show M + 1 - 1 = M by omega, ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show M + 1 - 1 = M by omega, mul_one] at h1
    have hdiv_le := sum_divisors_le M (by omega)
    have hlogM : Real.log (M : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hMn)
    have hfrac : ((M : ℝ) * (1 + Real.log (M : ℝ)) + (M : ℝ)) / A ≤ 3 * (M : ℝ) / Real.log (n : ℝ) := by
      have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have hnum : (M : ℝ) * (1 + Real.log (M : ℝ)) + (M : ℝ) ≤ 3 * (M : ℝ) * Real.log (n : ℝ) := by
        nlinarith only [hMnn, hlogM, hlogn_ge1]
      calc ((M : ℝ) * (1 + Real.log (M : ℝ)) + (M : ℝ)) / A
          ≤ (3 * (M : ℝ) * Real.log (n : ℝ)) / A := div_le_div_of_nonneg_right hnum (le_of_lt hA_pos)
        _ = 3 * (M : ℝ) / Real.log (n : ℝ) := by dsimp [A]; field_simp [ne_of_gt hlogn_pos]
    have hsum_le : (M : ℝ) * Real.log A +
        (∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) + (M : ℝ)) / A ≤
        (M : ℝ) * (2 * Real.log (Real.log (n : ℝ)) + 3) := by
      rw [hlogA]
      have hstep : (∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) + (M : ℝ)) / A ≤
          ((M : ℝ) * (1 + Real.log (M : ℝ)) + (M : ℝ)) / A :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hA_pos)
      have h3M : 3 * (M : ℝ) / Real.log (n : ℝ) ≤ 3 * (M : ℝ) :=
        div_le_self (by positivity) hlogn_ge1
      linarith [show (16 : ℝ) / t + 2 * C₀ / t = (16 + 2 * C₀) / t by ring]
    have hll := log_le_two_mul_sqrt (Real.log (n : ℝ)) hlogn_pos
    have hM_g : (M : ℝ) ≤ C₀ * (g / Real.log (n : ℝ)) := by
      calc (M : ℝ) ≤ C₀ * (1 / t) := by rw [mul_one_div]; exact hM_le_real
        _ ≤ C₀ * (g / Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hinv_t_le_g (le_of_lt hC₀_pos)
    have hstep2 : (M : ℝ) * (2 * Real.log (Real.log (n : ℝ)) + 3) ≤
        C₀ * (g / Real.log (n : ℝ)) * (7 * Real.sqrt (Real.log (n : ℝ))) := by
      have h7 : 2 * Real.log (Real.log (n : ℝ)) + 3 ≤ 7 * Real.sqrt (Real.log (n : ℝ)) := by nlinarith only [hll, hsq_logn_ge1]
      exact mul_le_mul hM_g h7 (by have : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlogn_ge1; linarith)
        (by positivity)
    have heq2 : C₀ * (g / Real.log (n : ℝ)) * (7 * Real.sqrt (Real.log (n : ℝ))) =
        7 * C₀ * g / Real.sqrt (Real.log (n : ℝ)) := by
      calc C₀ * (g / Real.log (n : ℝ)) * (7 * Real.sqrt (Real.log (n : ℝ)))
          = 7 * C₀ * g * Real.sqrt (Real.log (n : ℝ)) /
              (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) := by
            rw [Real.mul_self_sqrt (le_of_lt hlogn_pos)]; ring
        _ = 7 * C₀ * g / Real.sqrt (Real.log (n : ℝ)) := by
            field_simp [ne_of_gt hsq_logn_pos]
    linarith
  -- Error 3: ∑ log(4 μ_m + 2)
  have hErr3 : ∑ m ∈ Finset.Icc 1 M, Real.log (4 * μ m + 2) ≤
      (6 * C₀ + 16) * g / Real.sqrt (Real.log (n : ℝ)) := by
    have h1 : ∑ m ∈ Finset.Icc 1 M, Real.log (4 * μ m + 2) ≤
        ∑ m ∈ Finset.Icc 1 M, (Real.log A + (4 * μ m + 2) / A) := by
      refine Finset.sum_le_sum (fun m hm => ?_)
      have hzm := hz_bounds m hm
      have hμ0 : 0 ≤ μ m := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hzm.1)) (by linarith [hzm.2])
      exact log_le_log_add_div _ A (by linarith) hA_pos
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      show M + 1 - 1 = M by omega, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      show M + 1 - 1 = M by omega] at h1
    have hμ_sum : ∑ m ∈ Finset.Icc 1 M, μ m ≤ (1 + Real.log (n : ℝ)) ^ 2 / t := by
      have hterm : ∀ m ∈ Finset.Icc 1 M, μ m ≤ ((Nat.divisors m).card : ℝ) / ((m : ℝ) * t) := by
        intro m hm
        have hzm := hz_bounds m hm
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        have hz_sub : z m / (1 - z m) = 1 / (Real.exp ((m : ℝ) * t) - 1) := by
          have hmul : z m * Real.exp ((m : ℝ) * t) = 1 := by
            dsimp [z]; rw [← Real.exp_add]; simp
          have hne1 : 1 - z m ≠ 0 := by linarith [hzm.2]
          have hne2 : Real.exp ((m : ℝ) * t) - 1 ≠ 0 := by
            have : 1 < Real.exp ((m : ℝ) * t) := Real.one_lt_exp_iff.mpr (by nlinarith only [hm1, ht_pos])
            linarith
          field_simp [hne1, hne2]; linarith
        dsimp [μ]
        rw [mul_div_assoc, hz_sub]
        have hle : 1 / (Real.exp ((m : ℝ) * t) - 1) ≤ 1 / ((m : ℝ) * t) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [Real.add_one_le_exp ((m : ℝ) * t)])
        have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) (Nat.divisors m).card)
        linarith [show ((Nat.divisors m).card : ℝ) * (1 / ((m : ℝ) * t)) = ((Nat.divisors m).card : ℝ) / ((m : ℝ) * t) by ring]
      calc ∑ m ∈ Finset.Icc 1 M, μ m
          ≤ ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) / ((m : ℝ) * t) := Finset.sum_le_sum hterm
        _ = (∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) / (m : ℝ)) / t := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        _ ≤ (1 + Real.log (M : ℝ)) ^ 2 / t :=
            div_le_div_of_nonneg_right (sum_divisors_div_le M (by omega)) (le_of_lt ht_pos)
        _ ≤ (1 + Real.log (n : ℝ)) ^ 2 / t := by
            apply div_le_div_of_nonneg_right _ (le_of_lt ht_pos)
            have hlogM : Real.log (M : ℝ) ≤ Real.log (n : ℝ) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hMn)
            have hlogM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
            nlinarith only [hlogM, hlogM0]
    have h4μ_A : (4 * ∑ m ∈ Finset.Icc 1 M, μ m + (M : ℝ) * 2) / A ≤ (16 + 2 * C₀) / t := by
      have hnum1 : 4 * ((1 + Real.log (n : ℝ)) ^ 2 / t) / A ≤ 16 / t := by
        dsimp [A]
        rw [← mul_div_assoc, div_div, div_le_div_iff₀ (by positivity) ht_pos]
        have hsq4 : 4 * (1 + Real.log (n : ℝ)) ^ 2 ≤ 16 * Real.log (n : ℝ) ^ 2 := by
          nlinarith only [hlogn_ge1]
        nlinarith only [hsq4, ht_pos]
      have hnum2 : ((M : ℝ) * 2) / A ≤ 2 * C₀ / t := by
        have hA1 : (1 : ℝ) ≤ A := by dsimp [A]; nlinarith only [hlogn_ge1]
        calc ((M : ℝ) * 2) / A ≤ (M : ℝ) * 2 := div_le_self (by positivity) hA1
          _ ≤ (C₀ / t) * 2 := by linarith
          _ = 2 * C₀ / t := by ring
      have hstep : (4 * ∑ m ∈ Finset.Icc 1 M, μ m + (M : ℝ) * 2) / A ≤
          4 * ((1 + Real.log (n : ℝ)) ^ 2 / t) / A + ((M : ℝ) * 2) / A := by
        rw [add_div]
        have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_sum (by norm_num : (0 : ℝ) ≤ 4)) (le_of_lt hA_pos)
        linarith
      linarith [show (16 : ℝ) / t + 2 * C₀ / t = (16 + 2 * C₀) / t by ring]
    have hll := log_le_two_mul_sqrt (Real.log (n : ℝ)) hlogn_pos
    have hMlogA : (M : ℝ) * Real.log A ≤ 4 * C₀ * Real.sqrt (Real.log (n : ℝ)) / t := by
      rw [hlogA]
      have : (M : ℝ) * (2 * Real.log (Real.log (n : ℝ))) ≤ (C₀ / t) * (4 * Real.sqrt (Real.log (n : ℝ))) :=
        mul_le_mul hM_le_real (by linarith) (by have : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlogn_ge1; linarith)
          (by positivity)
      linarith [show (C₀ / t) * (4 * Real.sqrt (Real.log (n : ℝ))) = 4 * C₀ * Real.sqrt (Real.log (n : ℝ)) / t by ring]
    have hcomb : (M : ℝ) * Real.log A + (4 * ∑ m ∈ Finset.Icc 1 M, μ m + (M : ℝ) * 2) / A ≤
        (6 * C₀ + 16) * Real.sqrt (Real.log (n : ℝ)) * (1 / t) := by
      have : (16 + 2 * C₀) / t ≤ (16 + 2 * C₀) * Real.sqrt (Real.log (n : ℝ)) / t := by
        apply div_le_div_of_nonneg_right _ (le_of_lt ht_pos)
        nlinarith only [hsq_logn_ge1, hC₀_pos]
      linarith [show (6 * C₀ + 16) * Real.sqrt (Real.log (n : ℝ)) * (1 / t) =
        4 * C₀ * Real.sqrt (Real.log (n : ℝ)) / t + (16 + 2 * C₀) * Real.sqrt (Real.log (n : ℝ)) / t by ring]
    have hstep2 : (6 * C₀ + 16) * Real.sqrt (Real.log (n : ℝ)) * (1 / t) ≤
        (6 * C₀ + 16) * g / Real.sqrt (Real.log (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hinv_t_le_g (show 0 ≤ (6 * C₀ + 16) * Real.sqrt (Real.log (n : ℝ)) by positivity)
      have heq : (6 * C₀ + 16) * Real.sqrt (Real.log (n : ℝ)) * (g / Real.log (n : ℝ)) =
          (6 * C₀ + 16) * g / Real.sqrt (Real.log (n : ℝ)) := by
        calc (6 * C₀ + 16) * Real.sqrt (Real.log (n : ℝ)) * (g / Real.log (n : ℝ))
            = (6 * C₀ + 16) * g * Real.sqrt (Real.log (n : ℝ)) /
                (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) := by
              rw [Real.mul_self_sqrt (le_of_lt hlogn_pos)]; ring
          _ = (6 * C₀ + 16) * g / Real.sqrt (Real.log (n : ℝ)) := by
              field_simp [ne_of_gt hsq_logn_pos]
      linarith
    linarith

  exact ⟨hErr1, hErr2, hErr3⟩

lemma lower_bound_log_raw (n M : ℕ) (t : ℝ)
    (hn1 : 1 ≤ n) (hMn : M ≤ n) (ht_pos : 0 < t)
    (hW_le_n : ∑ m ∈ Finset.Icc 1 M, m *
      (Nat.floor (((expPrime n m : ℝ) + 1) * Real.exp (-(m : ℝ) * t) / (1 + Real.exp (-(m : ℝ) * t))) +
       Nat.floor ((((Nat.divisors m).card : ℝ) - 1) * Real.exp (-(m : ℝ) * t) / (1 - Real.exp (-(m : ℝ) * t)))) ≤ n) :
    let z : ℕ → ℝ := fun m => Real.exp (-(m : ℝ) * t)
    let k : ℕ → ℕ := fun m => Nat.floor (((expPrime n m : ℝ) + 1) * z m / (1 + z m))
    let r : ℕ → ℕ := fun m => Nat.floor ((((Nat.divisors m).card : ℝ) - 1) * z m / (1 - z m))
    let μ : ℕ → ℝ := fun m => ((Nat.divisors m).card : ℝ) * z m / (1 - z m)
    let W := ∑ m ∈ Finset.Icc 1 M, m * (k m + r m)
    let pow2Set := (Finset.range (Nat.log 2 n + 1)).image (fun j => 2 ^ j)
    (∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * Real.log ((1 + z m) / (1 - z m))) -
    (∑ m ∈ Finset.Icc 1 M, (if m ∈ pow2Set then Real.log (1 + z m) else 0)) -
    (∑ m ∈ Finset.Icc 1 M, Real.log ((expPrime n m : ℝ) + 1)) -
    (∑ m ∈ Finset.Icc 1 M, Real.log (4 * μ m + 2)) ≤
      Real.log (OMA.S_oeis_a301554.a n : ℝ) + -(W : ℝ) * t := by
  intro z k r μ W pow2Set
  have hz_bounds : ∀ m ∈ Finset.Icc 1 M, 0 < z m ∧ z m < 1 := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith only [hm1, ht_pos])⟩
  have hk_le : ∀ m ∈ Finset.Icc 1 M, k m ≤ expPrime n m := by
    intro m hm
    exact (binom_mode_bound (expPrime n m) (hz_bounds m hm).1 (hz_bounds m hm).2).1
  -- Apply combinatorial lower bound `a_ge_prod_choose`
  have ha_ge := a_ge_prod_choose n M (by omega) hMn k r hk_le hW_le_n
  -- Multiply by exp(-t * W) and apply mode bounds
  have hexp_W : ∏ m ∈ Finset.Icc 1 M, (z m ^ k m * z m ^ r m) = Real.exp (-(W : ℝ) * t) := by
    have h1 : ∀ m ∈ Finset.Icc 1 M, z m ^ k m * z m ^ r m = Real.exp (-((m * (k m + r m) : ℕ) : ℝ) * t) := by
      intro m _
      dsimp [z]
      rw [← pow_add, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [Finset.prod_congr rfl h1, ← Real.exp_sum]
    congr 1
    dsimp [W]
    rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    push_cast; ring
  have hmode_prod : ∏ m ∈ Finset.Icc 1 M,
        (((1 + z m) ^ expPrime n m / ((expPrime n m : ℝ) + 1)) *
          ((1 - z m)⁻¹ ^ (Nat.divisors m).card / (4 * μ m + 2))) ≤
      (OMA.S_oeis_a301554.a n : ℝ) * Real.exp (-(W : ℝ) * t) := by
    rw [← hexp_W]
    calc ∏ m ∈ Finset.Icc 1 M,
          (((1 + z m) ^ expPrime n m / ((expPrime n m : ℝ) + 1)) *
            ((1 - z m)⁻¹ ^ (Nat.divisors m).card / (4 * μ m + 2)))
        ≤ ∏ m ∈ Finset.Icc 1 M,
            (((Nat.choose (expPrime n m) (k m) : ℝ) * z m ^ k m) *
              ((Nat.choose ((Nat.divisors m).card - 1 + r m) (r m) : ℝ) * z m ^ r m)) := by
          refine Finset.prod_le_prod (fun m hm => ?_) (fun m hm => ?_)
          · have hzm := hz_bounds m hm
            have hμ0 : 0 ≤ μ m := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hzm.1)) (by linarith [hzm.2])
            exact mul_nonneg (div_nonneg (pow_nonneg (by linarith [hzm.1]) _) (by positivity))
              (div_nonneg (pow_nonneg (inv_nonneg.mpr (by linarith [hzm.2])) _) (by linarith))
          · have hzm := hz_bounds m hm
            have hd1 : 1 ≤ (Nat.divisors m).card :=
              Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)⟩
            have hb1 := (binom_mode_bound (expPrime n m) hzm.1 hzm.2).2
            have hb2 := neg_binom_mode_bound (Nat.divisors m).card hd1 hzm.1 hzm.2
            have hnn1 : 0 ≤ (1 + z m) ^ expPrime n m / ((expPrime n m : ℝ) + 1) :=
              div_nonneg (pow_nonneg (by linarith [hzm.1]) _) (by positivity)
            have hnn2 : 0 ≤ (1 - z m)⁻¹ ^ (Nat.divisors m).card / (4 * μ m + 2) := by
              have hμ0 : 0 ≤ μ m := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hzm.1)) (by linarith [hzm.2])
              exact div_nonneg (pow_nonneg (inv_nonneg.mpr (by linarith [hzm.2])) _) (by linarith)
            exact mul_le_mul hb1 hb2 hnn2 (le_trans hnn1 hb1)
      _ = (∏ m ∈ Finset.Icc 1 M,
            ((Nat.choose (expPrime n m) (k m) : ℝ) *
              (Nat.choose ((Nat.divisors m).card - 1 + r m) (r m) : ℝ))) *
            ∏ m ∈ Finset.Icc 1 M, (z m ^ k m * z m ^ r m) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl (fun m _ => by ring)
      _ ≤ (OMA.S_oeis_a301554.a n : ℝ) * ∏ m ∈ Finset.Icc 1 M, (z m ^ k m * z m ^ r m) :=
          mul_le_mul_of_nonneg_right ha_ge (Finset.prod_nonneg (fun m hm => by have := (hz_bounds m hm).1; positivity))
  have hlhs_pos : 0 < ∏ m ∈ Finset.Icc 1 M,
      (((1 + z m) ^ expPrime n m / ((expPrime n m : ℝ) + 1)) *
        ((1 - z m)⁻¹ ^ (Nat.divisors m).card / (4 * μ m + 2))) := by
    refine Finset.prod_pos (fun m hm => ?_)
    have hzm := hz_bounds m hm
    have hμ0 : 0 ≤ μ m := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hzm.1)) (by linarith [hzm.2])
    exact mul_pos (div_pos (pow_pos (by linarith [hzm.1]) _) (by positivity))
      (div_pos (pow_pos (inv_pos.mpr (by linarith [hzm.2])) _) (by linarith))
  have ha_pos : 0 < (OMA.S_oeis_a301554.a n : ℝ) := by
    have : 0 < (OMA.S_oeis_a301554.a n : ℝ) * Real.exp (-(W : ℝ) * t) := lt_of_lt_of_le hlhs_pos hmode_prod
    exact pos_of_mul_pos_left this (le_of_lt (Real.exp_pos _))
  -- Take logarithm of `hmode_prod`
  have hlog_raw := Real.log_le_log hlhs_pos hmode_prod
  rw [Real.log_mul (ne_of_gt ha_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog_raw
  rw [Real.log_prod (fun m hm => by
    have hzm := hz_bounds m hm
    have hμ0 : 0 ≤ μ m := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hzm.1)) (by linarith [hzm.2])
    exact ne_of_gt (mul_pos (div_pos (pow_pos (by linarith [hzm.1]) _) (by positivity))
      (div_pos (pow_pos (inv_pos.mpr (by linarith [hzm.2])) _) (by linarith))))] at hlog_raw
  -- Decompose each summand of `hlog_raw`
  have hlog_decomp : ∑ m ∈ Finset.Icc 1 M,
        Real.log (((1 + z m) ^ expPrime n m / ((expPrime n m : ℝ) + 1)) *
          ((1 - z m)⁻¹ ^ (Nat.divisors m).card / (4 * μ m + 2))) =
      (∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * Real.log ((1 + z m) / (1 - z m))) -
      (∑ m ∈ Finset.Icc 1 M, (if m ∈ pow2Set then Real.log (1 + z m) else 0)) -
      (∑ m ∈ Finset.Icc 1 M, Real.log ((expPrime n m : ℝ) + 1)) -
      (∑ m ∈ Finset.Icc 1 M, Real.log (4 * μ m + 2)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hzm := hz_bounds m hm
    have hμ0 : 0 ≤ μ m := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hzm.1)) (by linarith [hzm.2])
    have hd1 : 1 ≤ (Nat.divisors m).card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)⟩
    have h1 : 0 < 1 + z m := by linarith [hzm.1]
    have h2 : 0 < 1 - z m := by linarith [hzm.2]
    rw [Real.log_mul (ne_of_gt (div_pos (pow_pos h1 _) (by positivity)))
        (ne_of_gt (div_pos (pow_pos (inv_pos.mpr h2) _) (by linarith))),
      Real.log_div (ne_of_gt (pow_pos h1 _)) (by positivity),
      Real.log_div (ne_of_gt (pow_pos (inv_pos.mpr h2) _)) (by linarith),
      Real.log_pow, Real.log_pow, Real.log_inv, Real.log_div (ne_of_gt h1) (ne_of_gt h2)]
    have hep_eq : (expPrime n m : ℝ) = ((Nat.divisors m).card : ℝ) - (if m ∈ pow2Set then 1 else 0) := by
      dsimp [expPrime, pow2Set]
      split_ifs
      · rw [Nat.cast_sub hd1]; simp
      · simp
    rw [hep_eq]
    split_ifs <;> ring
  rw [hlog_decomp] at hlog_raw

  exact hlog_raw

lemma lower_bound_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      1 - ε ≤ Real.log (OMA.S_oeis_a301554.a n : ℝ) /
        (Real.pi * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)) := by
  set δ : ℝ := min (ε / 10) (1 / 20)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_20 : δ ≤ 1 / 20 := min_le_right _ _
  have hδ_le_eps : 10 * δ ≤ ε := by
    have : δ ≤ ε / 10 := min_le_left _ _
    linarith
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have hR_ex : ∃ R : ℕ, 1 ≤ R ∧
      (1 - δ) * (Real.pi ^ 2 / 8) ≤ ∑ r ∈ Finset.range R, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 2 := by
    have hlt : (1 - δ) * (Real.pi ^ 2 / 8) < Real.pi ^ 2 / 8 := by
      have hpi8 : 0 < Real.pi ^ 2 / 8 := by have := Real.pi_pos; positivity
      nlinarith only [hδ_pos, hpi8]
    have hev := (tendsto_odd_inv_sq.eventually (Ioi_mem_nhds hlt)).and (Filter.eventually_ge_atTop 1)
    rcases hev.exists with ⟨R, hR1, hR2⟩
    exact ⟨R, hR2, le_of_lt hR1⟩
  rcases hR_ex with ⟨R, hR1, hR_sum⟩
  set C₀ : ℝ := 6 / δ + 2
  have hC₀_ge : 122 ≤ C₀ := by
    dsimp [C₀]
    have : 120 ≤ 6 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    linarith
  have hC₀_pos : 0 < C₀ := by linarith
  set cR : ℝ := 3 + Real.log ((2 * R : ℕ) : ℝ)
  have hcR_pos : 0 < cR := by
    have h2R : (1 : ℝ) ≤ (2 * R : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * R)
    have : 0 ≤ Real.log ((2 * R : ℕ) : ℝ) := Real.log_nonneg h2R
    dsimp [cR]; linarith
  set K : ℝ := 2 * (1 + cR) + (C₀ + 3 * C₀ ^ 2) + 6 + 7 * C₀ + (6 * C₀ + 16)
  have hK_pos : 0 < K := by positivity
  set B : ℝ := max (max (K / δ) (9 / δ)) (max (2 * (1 + cR)) 2)
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
  set N0 : ℕ := max (max 1024 (Nat.ceil (C₀ ^ 2))) (Nat.ceil (Real.exp (B ^ 2)))
  filter_upwards [Filter.eventually_ge_atTop N0] with n hn
  have hn1024 : 1024 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_C₀ : C₀ ^ 2 ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have hn_exp : Real.exp (B ^ 2) ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge_B2 : B ^ 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp (B ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hn_exp
  have hB_ge2 : 2 ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  have hlogn_ge4 : 4 ≤ Real.log (n : ℝ) := by nlinarith only [hlogn_ge_B2, hB_ge2]
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hsq_logn_ge_B : B ≤ Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.le_sqrt (le_of_lt hB_pos) (le_of_lt hlogn_pos)]
    exact hlogn_ge_B2
  have hsq_logn_ge1 : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := by linarith
  have hsq_logn_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := by linarith
  set g := Real.pi * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)
  have hg_pos : 0 < g := by dsimp [g]; have := Real.pi_pos; positivity
  set t := (Real.pi / (2 * Real.sqrt 2 * (1 - δ))) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  have ht_pos : 0 < t := by dsimp [t]; have := Real.pi_pos; positivity
  have ht_le1 : t ≤ 1 := by
    have hsqn : (32 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt hn_pos)]
      have h1024 : (1024 : ℝ) ≤ n := by exact_mod_cast hn1024
      nlinarith only [h1024]
    have hrat : Real.log (n : ℝ) / (n : ℝ) ≤ 1 / 16 := by
      have hlog_sq := log_le_two_mul_sqrt (n : ℝ) hn_pos
      have hsq_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn_pos)
      rw [div_le_iff₀ hn_pos]
      nlinarith only [hlog_sq, hsq_sq, hsqn]
    have hsqrt_rat : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ≤ 1 / 4 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith⟩
    have hcoeff : Real.pi / (2 * Real.sqrt 2 * (1 - δ)) ≤ 4 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have h2 : Real.pi < 4 := Real.pi_lt_four
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [h1, h2, hδ_le_20]
    dsimp [t]
    nlinarith only [hcoeff, hsqrt_rat, Real.sqrt_nonneg (Real.log (n : ℝ) / (n : ℝ))]
  have hpi_t : Real.pi ^ 2 / (4 * t) = (1 - δ) * g / Real.log (n : ℝ) := by
    have hprod : 4 * t * g = Real.pi ^ 2 * Real.log (n : ℝ) / (1 - δ) := by
      dsimp [t, g]
      have hsq1 : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) = Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ) :=
        Real.sqrt_div (le_of_lt hlogn_pos) (n : ℝ)
      have hsq2 : Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2) =
          Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) / Real.sqrt 2 := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (le_of_lt hn_pos)]
      rw [hsq1, hsq2]
      have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
      have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsql_sq : Real.sqrt (Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) :=
        Real.sq_sqrt (le_of_lt hlogn_pos)
      field_simp [hsqn_ne, hsq2_ne, ne_of_gt h1mδ_pos]
      rw [hsql_sq, hsq2_sq]; ring
    rw [div_eq_div_iff (by positivity) (ne_of_gt hlogn_pos)]
    have hmul : 4 * t * g * (1 - δ) = Real.pi ^ 2 * Real.log (n : ℝ) := by
      rw [hprod]; field_simp [ne_of_gt h1mδ_pos]
    linarith
  have hinv_t_le_g : 1 / t ≤ g / Real.log (n : ℝ) := by
    have hpi4 : (1 : ℝ) ≤ Real.pi ^ 2 / 4 := by
      have h3 := Real.pi_gt_three; nlinarith only [h3]
    have h1 : 1 / t ≤ Real.pi ^ 2 / (4 * t) := by
      rw [show Real.pi ^ 2 / (4 * t) = (Real.pi ^ 2 / 4) * (1 / t) by ring]
      nlinarith only [hpi4, div_pos one_pos ht_pos]
    have h2 : (1 - δ) * g / Real.log (n : ℝ) ≤ g / Real.log (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hlogn_pos)
      nlinarith only [hδ_pos, hg_pos]
    linarith
  have hpi_t2 : Real.pi ^ 2 / (4 * t ^ 2) = 2 * (1 - δ) ^ 2 * ((n : ℝ) / Real.log (n : ℝ)) := by
    have ht2 : t ^ 2 = Real.pi ^ 2 / (8 * (1 - δ) ^ 2) * (Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp [t]
      rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (div_nonneg (le_of_lt hlogn_pos) (le_of_lt hn_pos))]
      ring
    rw [ht2]
    have hne1 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hne2 : 1 - δ ≠ 0 := ne_of_gt h1mδ_pos
    field_simp [hne1, hne2, ne_of_gt hlogn_pos, ne_of_gt hn_pos]
    ring
  have hinv_t_eq : 1 / t = (2 * Real.sqrt 2 * (1 - δ) / Real.pi) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
    dsimp [t]
    rw [Real.sqrt_div (le_of_lt hlogn_pos), Real.sqrt_div (le_of_lt hn_pos)]
    have hne1 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hne3 : Real.sqrt (Real.log (n : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlogn_pos)
    have hne4 : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
    field_simp [hne1, hne2, hne3, hne4, ne_of_gt h1mδ_pos]
  have hinv_t_le_sqn : 1 / t ≤ Real.sqrt (n : ℝ) := by
    rw [hinv_t_eq]
    have hcoeff : 2 * Real.sqrt 2 * (1 - δ) / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]
      have hlt := two_sqrt_two_lt_pi
      have hnn : 0 ≤ 2 * Real.sqrt 2 := by positivity
      nlinarith only [hlt, hnn, hδ_pos]
    have hrat : Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (div_le_self (le_of_lt hn_pos) hlogn_ge1)
    nlinarith only [hcoeff, hrat, Real.sqrt_nonneg ((n : ℝ) / Real.log (n : ℝ))]
  have hlog_inv_t_le : Real.log (1 / t) ≤ Real.log (n : ℝ) / 2 := by
    calc Real.log (1 / t) ≤ Real.log (Real.sqrt (n : ℝ)) :=
          Real.log_le_log (div_pos one_pos ht_pos) hinv_t_le_sqn
      _ = Real.log (n : ℝ) / 2 := Real.log_sqrt (le_of_lt hn_pos)
  have hlog_inv_t_ge : Real.log (n : ℝ) / 2 - Real.log (Real.log (n : ℝ)) / 2 - 1 ≤ Real.log (1 / t) := by
    have hcoeff : (1 / 2 : ℝ) ≤ 2 * Real.sqrt 2 * (1 - δ) / Real.pi := by
      have hsq2 : (6 / 5 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      rw [le_div_iff₀ Real.pi_pos]
      nlinarith only [hsq2, hpi4, hδ_le_20]
    have hinv_ge : (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ 1 / t := by
      rw [hinv_t_eq]
      exact mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
    have hlog_ge := Real.log_le_log (by positivity) hinv_ge
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr (div_pos hn_pos hlogn_pos))),
      Real.log_sqrt (div_nonneg (le_of_lt hn_pos) (le_of_lt hlogn_pos)),
      Real.log_div (ne_of_gt hn_pos) (ne_of_gt hlogn_pos),
      one_div, Real.log_inv] at hlog_ge
    linarith [log_two_le_one]
  set M := Nat.floor (C₀ / t)
  have hM_le_real : (M : ℝ) ≤ C₀ / t := Nat.floor_le (by positivity)
  have hM_gt_real : C₀ / t - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one (C₀ / t)]
  have hM_ge2 : 2 ≤ M := by
    have h1 : (2 : ℝ) ≤ C₀ / t := by rw [le_div_iff₀ ht_pos]; linarith
    exact Nat.le_floor h1
  have hMn : M ≤ n := by
    have h1 : (M : ℝ) ≤ C₀ * Real.sqrt (n : ℝ) := by
      calc (M : ℝ) ≤ C₀ * (1 / t) := by rw [mul_one_div]; exact hM_le_real
        _ ≤ C₀ * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left hinv_t_le_sqn (le_of_lt hC₀_pos)
    have h2 : C₀ ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (le_of_lt hC₀_pos) (le_of_lt hn_pos)]
      exact hn_C₀
    have h3 : (M : ℝ) ≤ (n : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
      nlinarith only [h1, h2, hsq, Real.sqrt_nonneg (n : ℝ)]
    exact_mod_cast h3
  have hMt_ge : 6 / δ + 1 ≤ (M : ℝ) * t := by
    have h1 : C₀ - t < (M : ℝ) * t := by
      have heq : (C₀ / t - 1) * t = C₀ - t := by field_simp [ne_of_gt ht_pos]
      nlinarith only [hM_gt_real, ht_pos, heq]
    dsimp [C₀] at h1
    linarith
  have hMt_ge12 : 12 ≤ (M : ℝ) * t := by
    have : 120 ≤ 6 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    linarith
  -- Define mode choices k and r
  let z : ℕ → ℝ := fun m => Real.exp (-(m : ℝ) * t)
  let k : ℕ → ℕ := fun m => Nat.floor (((expPrime n m : ℝ) + 1) * z m / (1 + z m))
  let r : ℕ → ℕ := fun m => Nat.floor ((((Nat.divisors m).card : ℝ) - 1) * z m / (1 - z m))
  let μ : ℕ → ℝ := fun m => ((Nat.divisors m).card : ℝ) * z m / (1 - z m)
  have hz_bounds : ∀ m ∈ Finset.Icc 1 M, 0 < z m ∧ z m < 1 := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith only [hm1, ht_pos])⟩
  have hk_le : ∀ m ∈ Finset.Icc 1 M, k m ≤ expPrime n m := by
    intro m hm
    exact (binom_mode_bound (expPrime n m) (hz_bounds m hm).1 (hz_bounds m hm).2).1
  -- Show W ≤ n
  set W := ∑ m ∈ Finset.Icc 1 M, m * (k m + r m)
  have h9log : 9 / Real.log (n : ℝ) ≤ δ := by
    have h9B : 9 / δ ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
    have hB_le_log : B ≤ Real.log (n : ℝ) := by nlinarith only [hlogn_ge_B2, hB_ge2]
    rw [div_le_iff₀ hlogn_pos]
    rw [div_le_iff₀ hδ_pos] at h9B
    nlinarith only [h9B, hB_le_log, hδ_pos]
  have hW_le_n : W ≤ n :=
    lower_bound_W_le_n n M δ t ht_pos ht_le1 hδ_pos hδ_le_20 hn_pos hlogn_pos hpi_t2 hlog_inv_t_le h9log
  have hlog_raw := lower_bound_log_raw n M t (by omega) hMn ht_pos hW_le_n
  dsimp only at hlog_raw
  -- Common parameter `E_log`
  set E_log : ℝ := Real.log (Real.log (n : ℝ)) / 2 + cR
  have hE_log_le : E_log ≤ (1 + cR) * Real.sqrt (Real.log (n : ℝ)) := by
    have hll := log_le_two_mul_sqrt (Real.log (n : ℝ)) hlogn_pos
    dsimp [E_log]; nlinarith only [hll, hcR_pos, hsq_logn_ge1]
  have hE_log_half : E_log ≤ Real.log (n : ℝ) / 2 := by
    have hB_cR : 2 * (1 + cR) ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
    have hsq_sq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hlogn_pos)
    nlinarith only [hE_log_le, hB_cR, hsq_logn_ge_B, hsq_sq, hsq_logn_pos]
  have hPieceA : (1 - δ) ^ 3 * g * (1 / 2 - E_log / Real.log (n : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * Real.log ((1 + z m) / (1 - z m)) :=
    lower_bound_pieceA n M R δ t g E_log cR hM_ge2 ht_pos hδ_pos hδ_le_20 h1mδ_pos hlogn_pos
      hR_sum hpi_t hMt_ge hlog_inv_t_ge rfl rfl hE_log_half
  have hPieceB : (1 - δ) ^ 3 * g * (1 / 2 - E_log / Real.log (n : ℝ)) - (C₀ + 3 * C₀ ^ 2) / t ≤
      (W : ℝ) * t :=
    lower_bound_pieceB n M R δ C₀ t g E_log cR hM_ge2 ht_pos hδ_pos hδ_le_20 h1mδ_pos hC₀_pos
      hlogn_pos hR_sum hpi_t hM_le_real hMt_ge hMt_ge12 hlog_inv_t_ge rfl rfl hE_log_half
  have ⟨hErr1, hErr2, hErr3⟩ :=
    lower_bound_errors n M C₀ t g hn1024 hM_ge2 hMn hC₀_pos ht_pos hM_le_real hlogn_ge1 rfl hinv_t_le_g
  -- Combine all pieces!
  have hcomb_main : (1 - δ) ^ 3 * g - K * g / Real.sqrt (Real.log (n : ℝ)) ≤
      Real.log (OMA.S_oeis_a301554.a n : ℝ) := by
    have hAB : (1 - δ) ^ 3 * g - 2 * E_log * g / Real.log (n : ℝ) - (C₀ + 3 * C₀ ^ 2) / t ≤
        (W : ℝ) * t + ∑ m ∈ Finset.Icc 1 M, ((Nat.divisors m).card : ℝ) * Real.log ((1 + z m) / (1 - z m)) := by
      have h1m3 : (1 - δ) ^ 3 ≤ 1 := by
        have h1 : (1 - δ) ^ 2 ≤ 1 := by nlinarith only [hδ_pos, hδ_le_20]
        nlinarith only [h1, hδ_pos, hδ_le_20]
      have hE_nn : 0 ≤ E_log := by
        have : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlogn_ge1
        dsimp [E_log]; linarith
      have h2 : (1 - δ) ^ 3 * (2 * E_log * g / Real.log (n : ℝ)) ≤ 2 * E_log * g / Real.log (n : ℝ) := by
        have hnn : 0 ≤ 2 * E_log * g / Real.log (n : ℝ) := by positivity
        nlinarith only [h1m3, hnn]
      have heq : 2 * ((1 - δ) ^ 3 * g * (1 / 2 - E_log / Real.log (n : ℝ))) =
          (1 - δ) ^ 3 * g - (1 - δ) ^ 3 * (2 * E_log * g / Real.log (n : ℝ)) := by ring
      linarith only [hPieceA, hPieceB, h2, heq]
    have hE_bd : 2 * E_log * g / Real.log (n : ℝ) ≤ 2 * (1 + cR) * g / Real.sqrt (Real.log (n : ℝ)) := by
      have hsq : Real.sqrt (Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt (le_of_lt hlogn_pos)
      rw [div_le_div_iff₀ hlogn_pos hsq_logn_pos]
      have h1 : 2 * E_log * g * Real.sqrt (Real.log (n : ℝ)) ≤
          2 * ((1 + cR) * Real.sqrt (Real.log (n : ℝ))) * g * Real.sqrt (Real.log (n : ℝ)) := by
        calc 2 * E_log * g * Real.sqrt (Real.log (n : ℝ))
            = E_log * (2 * g * Real.sqrt (Real.log (n : ℝ))) := by ring
          _ ≤ ((1 + cR) * Real.sqrt (Real.log (n : ℝ))) * (2 * g * Real.sqrt (Real.log (n : ℝ))) :=
              mul_le_mul_of_nonneg_right hE_log_le (by positivity)
          _ = 2 * ((1 + cR) * Real.sqrt (Real.log (n : ℝ))) * g * Real.sqrt (Real.log (n : ℝ)) := by ring
      have h2 : 2 * ((1 + cR) * Real.sqrt (Real.log (n : ℝ))) * g * Real.sqrt (Real.log (n : ℝ)) =
          2 * (1 + cR) * g * Real.log (n : ℝ) := by
        calc 2 * ((1 + cR) * Real.sqrt (Real.log (n : ℝ))) * g * Real.sqrt (Real.log (n : ℝ))
            = 2 * (1 + cR) * g * (Real.sqrt (Real.log (n : ℝ)) ^ 2) := by ring
          _ = 2 * (1 + cR) * g * Real.log (n : ℝ) := by rw [hsq]
      linarith only [h1, h2]
    have hC_bd : (C₀ + 3 * C₀ ^ 2) / t ≤ (C₀ + 3 * C₀ ^ 2) * g / Real.sqrt (Real.log (n : ℝ)) := by
      have h1 : (C₀ + 3 * C₀ ^ 2) / t ≤ (C₀ + 3 * C₀ ^ 2) * (g / Real.log (n : ℝ)) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hinv_t_le_g (by positivity)
      have h2 : g / Real.log (n : ℝ) ≤ g / Real.sqrt (Real.log (n : ℝ)) := by
        apply div_le_div_of_nonneg_left (le_of_lt hg_pos) hsq_logn_pos
        have hsq : Real.sqrt (Real.log (n : ℝ)) ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt (le_of_lt hlogn_pos)
        nlinarith only [hsq, hsq_logn_ge1]
      have h3 : (C₀ + 3 * C₀ ^ 2) * (g / Real.log (n : ℝ)) ≤
          (C₀ + 3 * C₀ ^ 2) * (g / Real.sqrt (Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith only [h1, h3, show (C₀ + 3 * C₀ ^ 2) * (g / Real.sqrt (Real.log (n : ℝ))) =
        (C₀ + 3 * C₀ ^ 2) * g / Real.sqrt (Real.log (n : ℝ)) by ring]
    have hK_eq : K * g / Real.sqrt (Real.log (n : ℝ)) =
        2 * (1 + cR) * g / Real.sqrt (Real.log (n : ℝ)) +
        (C₀ + 3 * C₀ ^ 2) * g / Real.sqrt (Real.log (n : ℝ)) +
        6 * g / Real.sqrt (Real.log (n : ℝ)) +
        7 * C₀ * g / Real.sqrt (Real.log (n : ℝ)) +
        (6 * C₀ + 16) * g / Real.sqrt (Real.log (n : ℝ)) := by
      dsimp [K]; ring
    linarith only [hlog_raw, hAB, hE_bd, hC_bd, hErr1, hErr2, hErr3, hK_eq]
  have hK_sq : K / Real.sqrt (Real.log (n : ℝ)) ≤ δ := by
    have hKB : K / δ ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
    rw [div_le_iff₀ hsq_logn_pos]
    rw [div_le_iff₀ hδ_pos] at hKB
    nlinarith only [hKB, hsq_logn_ge_B, hδ_pos]
  have h1m3 : 1 - 3 * δ ≤ (1 - δ) ^ 3 := by
    have hdiff : (1 - δ) ^ 3 - (1 - 3 * δ) = δ ^ 2 * (3 - δ) := by ring
    have hnn : 0 ≤ δ ^ 2 * (3 - δ) := by nlinarith only [sq_nonneg δ, hδ_le_20]
    linarith only [hdiff, hnn]
  rw [le_div_iff₀ hg_pos]
  have hstep : (1 - ε) * g ≤ ((1 - δ) ^ 3 - K / Real.sqrt (Real.log (n : ℝ))) * g := by
    have hle_eps : 1 - ε ≤ (1 - δ) ^ 3 - K / Real.sqrt (Real.log (n : ℝ)) := by
      linarith only [h1m3, hK_sq, hδ_le_eps, hδ_pos]
    exact mul_le_mul_of_nonneg_right hle_eps (le_of_lt hg_pos)
  linarith only [hstep, hcomb_main, show ((1 - δ) ^ 3 - K / Real.sqrt (Real.log (n : ℝ))) * g =
    (1 - δ) ^ 3 * g - K * g / Real.sqrt (Real.log (n : ℝ)) by ring]

lemma main_proof :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log (OMA.S_oeis_a301554.a n : ℝ))
      (fun n : ℕ => Real.pi * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 2)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hev := (upper_bound_eventually (ε / 2) (by linarith)).and
      (lower_bound_eventually (ε / 2) (by linarith))
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rcases hN n hn with ⟨hup, hlo⟩
    rw [Real.dist_eq, abs_lt]
    simp only [Pi.div_apply]
    constructor <;> linarith
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have := Real.pi_pos
    exact ne_of_gt (by positivity)

end OEIS_A301554_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a301554.main :=
  OEIS_A301554_Proof.main_proof
