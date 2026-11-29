import OMAStatements.S_mo_220010
import Mathlib

namespace OMA.P_mo_220010

open Filter Topology BoundedContinuousFunction

abbrev X := ℕ →ᵇ ℝ

/-- limit multiplier `1/(n+1)` -/
noncomputable def mlim : X :=
  ofNormedAddCommGroupDiscrete (fun n : ℕ => 1 / ((n : ℝ) + 1)) 1 (by
    intro n
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith)

noncomputable def mf (k n : ℕ) : ℝ :=
  if n = k then 0 else max (1 / ((n : ℝ) + 1)) (1 / ((k : ℝ) + 1))

lemma mf_abs_le (k n : ℕ) : |mf k n| ≤ 1 := by
  unfold mf
  split_ifs
  · simp
  · rw [abs_of_nonneg (le_trans (by positivity) (le_max_right _ _))]
    apply max_le
    · rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
    · rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith

noncomputable def mk (k : ℕ) : X :=
  ofNormedAddCommGroupDiscrete (mf k) 1 (fun n => by rw [Real.norm_eq_abs]; exact mf_abs_le k n)

lemma mk_apply (k n : ℕ) : mk k n = mf k n := rfl
lemma mlim_apply (n : ℕ) : mlim n = 1 / ((n : ℝ) + 1) := rfl

lemma dist_mk (k : ℕ) : ‖mk k - mlim‖ ≤ 1 / ((k : ℝ) + 1) := by
  rw [norm_le (by positivity)]
  intro n
  rw [coe_sub, Pi.sub_apply, mk_apply, mlim_apply, Real.norm_eq_abs]
  unfold mf
  split_ifs with h
  · subst h; rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
  · rcases le_total (1 / ((n : ℝ) + 1)) (1 / ((k : ℝ) + 1)) with h1 | h1
    · rw [max_eq_right h1, abs_of_nonneg (by linarith)]
      have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · rw [max_eq_left h1]; simp; positivity

lemma tendsto_mk : Tendsto mk atTop (𝓝 mlim) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun k => norm_nonneg _) dist_mk tendsto_one_div_add_atTop_nhds_zero_nat

noncomputable def T (k : ℕ) : X →L[ℝ] X := ContinuousLinearMap.mul ℝ X (mk k)
noncomputable def S : X →L[ℝ] X := ContinuousLinearMap.mul ℝ X mlim

lemma tendsto_T : Tendsto T atTop (𝓝 S) :=
  ((ContinuousLinearMap.mul ℝ X).continuous.tendsto mlim).comp tendsto_mk

noncomputable def delta (k : ℕ) : X :=
  ofNormedAddCommGroupDiscrete (fun n => if n = k then (1:ℝ) else 0) 1 (fun n => by
    split_ifs <;> simp)

lemma delta_apply (k n : ℕ) : delta k n = if n = k then (1:ℝ) else 0 := rfl

lemma ker_S : LinearMap.ker (S : X →ₗ[ℝ] X) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  ext n
  have := congrArg (fun f : X => f n) hx
  simp only [S, ContinuousLinearMap.mul_apply', coe_mul, Pi.mul_apply, coe_zero,
    Pi.zero_apply, mlim_apply] at this
  have h0 : mlim n ≠ 0 := by rw [mlim_apply]; positivity
  simpa [h0] using this

lemma mem_ker_T (k : ℕ) (x : X) : x ∈ LinearMap.ker (T k : X →ₗ[ℝ] X) ↔ ∀ n, mf k n * x n = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h n
    have := congrArg (fun f : X => f n) h
    simpa [T, mk_apply] using this
  · intro h
    ext n
    simpa [T, mk_apply] using h n

lemma mf_ne (k n : ℕ) (h : n ≠ k) : mf k n ≠ 0 := by
  unfold mf; rw [if_neg h]
  exact ne_of_gt (lt_of_lt_of_le (by positivity) (le_max_right _ _))

lemma ker_T_le (k : ℕ) : LinearMap.ker (T k : X →ₗ[ℝ] X) ≤ Submodule.span ℝ {delta k} := by
  intro x hx
  rw [mem_ker_T] at hx
  rw [Submodule.mem_span_singleton]
  refine ⟨x k, ?_⟩
  ext n
  simp only [coe_smul, Pi.smul_apply, delta_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp
  · have := hx n
    rw [mul_eq_zero] at this
    rcases this with h1 | h1
    · exact absurd h1 (mf_ne k n h)
    · simp [h1]

lemma delta_mem (k : ℕ) : delta k ∈ LinearMap.ker (T k : X →ₗ[ℝ] X) := by
  rw [mem_ker_T]
  intro n
  rw [delta_apply]
  split_ifs with h
  · subst h; simp [mf]
  · simp

lemma delta_ne (k : ℕ) : delta k ≠ 0 := by
  intro h
  have := congrArg (fun f : X => f k) h
  simp [delta_apply] at this

noncomputable def ev (k : ℕ) : X →ₗ[ℝ] ℝ := (evalCLM ℝ k : X →L[ℝ] ℝ)

lemma range_T (k : ℕ) : LinearMap.range (T k : X →ₗ[ℝ] X) = LinearMap.ker (ev k) := by
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    simp [ev, T, mk_apply, mf]
  · intro hy
    have hy' : y k = 0 := by simpa [ev] using hy
    let x : X := ofNormedAddCommGroupDiscrete (fun n => y n / mf k n) (‖y‖ * ((k : ℝ) + 1))
      (fun n => by
        rw [Real.norm_eq_abs, abs_div]
        by_cases h : n = k
        · subst h; simp [mf]; positivity
        · have hpos : 0 < |mf k n| := abs_pos.mpr (mf_ne k n h)
          have hlow : 1 / ((k : ℝ) + 1) ≤ |mf k n| := by
            unfold mf; rw [if_neg h]
            rw [abs_of_pos (lt_of_lt_of_le (by positivity) (le_max_right _ _))]
            exact le_max_right _ _
          rw [div_le_iff₀ hpos]
          have h1 : |y n| ≤ ‖y‖ := by
            rw [← Real.norm_eq_abs]; exact norm_coe_le_norm y n
          calc |y n| ≤ ‖y‖ := h1
            _ = ‖y‖ * ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := by field_simp
            _ ≤ ‖y‖ * ((k : ℝ) + 1) * |mf k n| := by
                apply mul_le_mul_of_nonneg_left hlow; positivity)
    refine ⟨x, ?_⟩
    ext n
    simp only [T, ContinuousLinearMap.mul_apply', coe_mul, Pi.mul_apply, mk_apply]
    show mf k n * (y n / mf k n) = y n
    by_cases h : n = k
    · subst h; simp [mf, hy']
    · field_simp [mf_ne k n h]

lemma fredholm_T (k : ℕ) : OMA.S_mo_220010.IsFredholm (T k) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Submodule.finiteDimensional_of_le (ker_T_le k)
  · rw [range_T]
    have : (LinearMap.ker (ev k) : Set X) = (fun f : X => f k) ⁻¹' {0} := by
      ext f; simp [ev]
    rw [this]
    exact IsClosed.preimage (continuous_eval_const k) isClosed_singleton
  · rw [range_T]
    exact LinearEquiv.finiteDimensional (ev k).quotKerEquivRange.symm

lemma nullity_T (k : ℕ) : 1 ≤ OMA.S_mo_220010.nullity (T k) := by
  unfold OMA.S_mo_220010.nullity
  have : Module.rank ℝ (LinearMap.ker (T k : X →ₗ[ℝ] X)) ≠ 0 := by
    refine ((rank_pos_iff_exists_ne_zero (R := ℝ) (M := LinearMap.ker (T k : X →ₗ[ℝ] X))).2 ?_).ne'
    exact ⟨⟨delta k, delta_mem k⟩, by simpa using delta_ne k⟩
  rw [Order.one_le_iff_ne_zero]
  simpa [Cardinal.toENat_eq_zero] using this

lemma nullity_S : OMA.S_mo_220010.nullity S = 0 := by
  unfold OMA.S_mo_220010.nullity
  rw [ker_S]
  simp

end OMA.P_mo_220010

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220010.main) := by
  intro h
  have := h ℝ OMA.P_mo_220010.X OMA.P_mo_220010.T OMA.P_mo_220010.S
    OMA.P_mo_220010.fredholm_T OMA.P_mo_220010.tendsto_T
  rw [OMA.P_mo_220010.nullity_S] at this
  have h1 : (1 : ℕ∞) ≤ Filter.limsup (fun k => OMA.S_mo_220010.nullity (OMA.P_mo_220010.T k))
      Filter.atTop :=
    Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall OMA.P_mo_220010.nullity_T)
  exact absurd (le_trans h1 this) (by simp)
