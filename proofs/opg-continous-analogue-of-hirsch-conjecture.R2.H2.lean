import OMAReductions.R_opg_continous_analogue_of_hirsch_conjecture_R2
import Mathlib

/-! Step H2 of reduction opg-continous-analogue-of-hirsch-conjecture.R2: every bounded polytope
with nonempty interior has, for each `μ > 0`, an interior stationary point of the logarithmic
barrier `⟪c, x⟫ - μ ∑ log (bᵢ - ⟪Aᵢ, x⟫)`.

The argument is the one of the merged root proof `proofs/opg-continous-analogue-of-hirsch-conjecture.lean`
on main (credit @mbilenko03), whose lemmas `exists_barrier_min` and `stationarity` prove this for
its explicit polytope; here they are restated for an arbitrary polytope. The barrier is minimised
on the compact set where every slack is at least a small `δ`; outside that set the barrier exceeds
its value at a fixed interior point, so the minimiser is a global minimiser on the interior, and its
first variation vanishes in every direction. -/

open scoped BigOperators RealInnerProductSpace Topology
open Set Filter Real
open OMA.S_opg_continous_analogue_of_hirsch_conjecture

namespace HirschGen

variable {d n : ℕ} (A : Fin n → Space d) (b : Fin n → ℝ) (c : Space d)

noncomputable def slack (x : Space d) (i : Fin n) : ℝ := b i - inner ℝ (A i) x

noncomputable def bar (μ : ℝ) (x : Space d) : ℝ :=
  inner ℝ c x - μ * ∑ i : Fin n, Real.log (slack A b x i)

lemma continuous_slack (i : Fin n) : Continuous fun x : Space d => slack A b x i := by
  unfold slack
  exact continuous_const.sub (continuous_const.inner continuous_id)

lemma strictRegion_open : IsOpen (strictRegion A b) := by
  have h : strictRegion A b = ⋂ i : Fin n, {x : Space d | inner ℝ (A i) x < b i} := by
    ext x; simp [strictRegion]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_const.inner continuous_id) continuous_const

lemma slack_pos {x : Space d} (hx : x ∈ strictRegion A b) (i : Fin n) : 0 < slack A b x i := by
  have h : inner ℝ (A i) x < b i := hx i
  unfold slack
  linarith

lemma stationary {μ : ℝ} {x : Space d} (hx : x ∈ strictRegion A b)
    (hmin : IsMinOn (bar A b c μ) (strictRegion A b) x) (v : Space d) :
    inner ℝ c v + ∑ i : Fin n, (μ / slack A b x i) * inner ℝ (A i) v = 0 := by
  have hloc : IsLocalMin (bar A b c μ) x :=
    hmin.isLocalMin ((strictRegion_open A b).mem_nhds hx)
  let g : ℝ → Space d := fun s => x + s • v
  have hg0 : g 0 = x := by simp [g, zero_smul]
  have hgcont : Continuous g :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hloc0 : IsLocalMin (bar A b c μ) (g 0) := by simpa [hg0] using hloc
  have hgloc : IsLocalMin (bar A b c μ ∘ g) 0 :=
    hloc0.comp_continuous hgcont.continuousAt
  have hpath : HasDerivAt g v 0 := by
    have hsmul : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact (hasDerivAt_const_add_iff x).2 hsmul
  have hobj : HasDerivAt (fun s => inner ℝ c (g s)) (inner ℝ c v) 0 := by
    have h := HasDerivAt.inner ℝ (hasDerivAt_const 0 c) hpath
    simp [inner_zero_left] at h
    exact h
  have hslack : ∀ i, HasDerivAt (fun s => slack A b (g s) i) (-inner ℝ (A i) v) 0 := by
    intro i
    have hc := hasDerivAt_const (0 : ℝ) (b i)
    have hi := HasDerivAt.inner ℝ (hasDerivAt_const 0 (A i)) hpath
    have hs := hc.sub hi
    simp [slack, inner_zero_left] at hs ⊢
    exact hs
  have hpos : ∀ i, 0 < slack A b x i := fun i => slack_pos A b hx i
  have hlog : ∀ i, HasDerivAt (fun s => Real.log (slack A b (g s) i))
      ((-inner ℝ (A i) v) / slack A b x i) 0 := by
    intro i
    have hne : slack A b (g 0) i ≠ 0 := by
      rw [hg0]
      exact (hpos i).ne'
    have h := (hslack i).log hne
    rw [hg0] at h
    exact h
  have hsum : HasDerivAt (fun s => ∑ i : Fin n, Real.log (slack A b (g s) i))
      (∑ i : Fin n, (-inner ℝ (A i) v) / slack A b x i) 0 :=
    HasDerivAt.fun_sum fun i _ => hlog i
  have hbar : HasDerivAt (fun s => bar A b c μ (g s))
      (inner ℝ c v - μ * ∑ i : Fin n, (-inner ℝ (A i) v) / slack A b x i) 0 := by
    unfold bar
    exact hobj.sub (hsum.const_mul μ)
  have hzero := hgloc.hasDerivAt_eq_zero hbar
  have hrewrite : inner ℝ c v - μ * ∑ i : Fin n, (-inner ℝ (A i) v) / slack A b x i =
      inner ℝ c v + ∑ i : Fin n, (μ / slack A b x i) * inner ℝ (A i) v := by
    have hneg : ∑ i : Fin n, (-inner ℝ (A i) v) / slack A b x i =
        -(∑ i : Fin n, inner ℝ (A i) v / slack A b x i) := by
      simp [neg_div, Finset.sum_neg_distrib]
    rw [hneg]
    have h1 : inner ℝ c v - μ * -(∑ i : Fin n, inner ℝ (A i) v / slack A b x i) =
        inner ℝ c v + μ * ∑ i : Fin n, inner ℝ (A i) v / slack A b x i := by
      ring
    rw [h1, Finset.mul_sum]
    refine congrArg (fun s => inner ℝ c v + s) ?_
    refine Finset.sum_congr rfl ?_
    intro i _
    field_simp [(hpos i).ne']
  linarith

theorem exists_min (R μ : ℝ)
    (hbdd : ∀ x : Space d, (∀ i : Fin n, inner ℝ (A i) x ≤ b i) → ‖x‖ ≤ R)
    (hne : (strictRegion A b).Nonempty) (hμ : 0 < μ) :
    ∃ x : Space d, x ∈ strictRegion A b ∧ IsMinOn (bar A b c μ) (strictRegion A b) x := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hpos0 : ∀ i, 0 < slack A b x₀ i := fun i => slack_pos A b hx₀ i
  obtain ⟨m₀, hm₀, hm₀le⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ i, m₀ ≤ slack A b x₀ i := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact ⟨1, one_pos, fun i => i.elim0⟩
    · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨j, hj⟩ := Finite.exists_min (fun i => slack A b x₀ i)
      exact ⟨slack A b x₀ j, hpos0 j, hj⟩
  let C : Set (Space d) := {x | ∀ i : Fin n, inner ℝ (A i) x ≤ b i}
  have hstrictC : strictRegion A b ⊆ C := fun x hx i => (hx i).le
  have hR0 : 0 ≤ R := (norm_nonneg x₀).trans (hbdd x₀ (hstrictC hx₀))
  let U : ℝ := 1 + ∑ i : Fin n, (|b i| + ‖A i‖ * R)
  have hterm_nn : ∀ i, 0 ≤ |b i| + ‖A i‖ * R := fun i =>
    add_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) hR0)
  have hUpos : 0 < U := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hterm_nn i)
    simp only [U]
    linarith
  have hslack_le : ∀ y ∈ C, ∀ i, slack A b y i ≤ U := by
    intro y hy i
    have hyR : ‖y‖ ≤ R := hbdd y hy
    have h1 : |inner ℝ (A i) y| ≤ ‖A i‖ * ‖y‖ := abs_real_inner_le_norm _ _
    have h2 : ‖A i‖ * ‖y‖ ≤ ‖A i‖ * R := mul_le_mul_of_nonneg_left hyR (norm_nonneg _)
    have h3 : |b i| + ‖A i‖ * R ≤ ∑ j : Fin n, (|b j| + ‖A j‖ * R) :=
      Finset.single_le_sum (f := fun j => |b j| + ‖A j‖ * R) (fun j _ => hterm_nn j)
        (Finset.mem_univ i)
    have h4 := neg_abs_le (inner ℝ (A i) y)
    have h5 := le_abs_self (b i)
    simp only [slack, U]
    linarith
  have hobj_low : ∀ y ∈ C, -(‖c‖ * R) ≤ inner ℝ c y := by
    intro y hy
    have hyR : ‖y‖ ≤ R := hbdd y hy
    have h1 : |inner ℝ c y| ≤ ‖c‖ * ‖y‖ := abs_real_inner_le_norm _ _
    have h2 : ‖c‖ * ‖y‖ ≤ ‖c‖ * R := mul_le_mul_of_nonneg_left hyR (norm_nonneg _)
    have h4 := neg_abs_le (inner ℝ c y)
    linarith
  set nR : ℝ := (n : ℝ)
  set E : ℝ := bar A b c μ x₀ + ‖c‖ * R
  let δ : ℝ := min m₀ (Real.exp (-E / μ - (nR - 1) * Real.log U - 1))
  have hδ : 0 < δ := lt_min hm₀ (Real.exp_pos _)
  let K : Set (Space d) := {x | ∀ i : Fin n, δ ≤ slack A b x i}
  have hKstrict : K ⊆ strictRegion A b := by
    intro x hx i
    have hp : 0 < slack A b x i := lt_of_lt_of_le hδ (hx i)
    unfold slack at hp
    show inner ℝ (A i) x < b i
    linarith
  have hKclosed : IsClosed K := by
    have h : K = ⋂ i : Fin n, {x : Space d | δ ≤ slack A b x i} := by
      ext x; simp [K]
    rw [h]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_slack A b i)
  have hKcompact : IsCompact K :=
    (OMA.R_opg_continous_analogue_of_hirsch_conjecture_R2.polytope_isCompact_of_norm_bound
      A b R hbdd).of_isClosed_subset hKclosed (hKstrict.trans hstrictC)
  have hx₀K : x₀ ∈ K := fun i => le_trans (min_le_left _ _) (hm₀le i)
  have hcont : ContinuousOn (bar A b c μ) K := by
    have hlog : ContinuousOn (fun x => ∑ i : Fin n, Real.log (slack A b x i)) K :=
      continuousOn_finsetSum Finset.univ fun i _ =>
        ((continuous_slack A b i).continuousOn).log fun x hx =>
          (lt_of_lt_of_le hδ (hx i)).ne'
    unfold bar
    exact (Continuous.inner continuous_const continuous_id).continuousOn.sub
      (continuousOn_const.mul hlog)
  obtain ⟨x, hxK, hxMin⟩ := hKcompact.exists_isMinOn ⟨x₀, hx₀K⟩ hcont
  have hxS : x ∈ strictRegion A b := hKstrict hxK
  rw [IsMinOn, IsMinFilter, Filter.Eventually, Filter.mem_principal] at hxMin
  have hanchor : bar A b c μ x ≤ bar A b c μ x₀ := hxMin hx₀K
  have houtside : ∀ y ∈ strictRegion A b, y ∉ K → bar A b c μ x₀ < bar A b c μ y := by
    intro y hy hyK
    have hyC : y ∈ C := hstrictC hy
    have hypos : ∀ i, 0 < slack A b y i := fun i => slack_pos A b hy i
    obtain ⟨j, hj⟩ : ∃ j : Fin n, slack A b y j < δ := by
      by_contra hnone
      push_neg at hnone
      exact hyK hnone
    set Aexp : ℝ := Real.log (slack A b y j) + (nR - 1) * Real.log U
    have hlogj : Real.log (slack A b y j) < Real.log δ := Real.log_lt_log (hypos j) hj
    have hδle : δ ≤ Real.exp (-E / μ - (nR - 1) * Real.log U - 1) := min_le_right _ _
    have hlogδ : Real.log δ ≤ -E / μ - (nR - 1) * Real.log U - 1 := by
      have hlogle := Real.log_le_log hδ hδle
      simpa [Real.log_exp] using hlogle
    have hrest : ∑ i ∈ Finset.univ.erase j, Real.log (slack A b y i) ≤
        ∑ i ∈ Finset.univ.erase j, Real.log U := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact Real.log_le_log (hypos i) (hslack_le y hyC i)
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact j.elim0)
    have hcard : (((Finset.univ : Finset (Fin n)).erase j).card : ℝ) = nR - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hn1]
      simp [nR]
    have hconst : ∑ i ∈ Finset.univ.erase j, Real.log U = (nR - 1) * Real.log U := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => Real.log (slack A b y i))
      (Finset.mem_univ j)
    have hsumle : ∑ i : Fin n, Real.log (slack A b y i) ≤ Aexp := by
      rw [← hsplit]
      have : ∑ i ∈ Finset.univ.erase j, Real.log (slack A b y i) ≤ (nR - 1) * Real.log U := by
        linarith
      simp only [Aexp]
      linarith
    have hobj : -(‖c‖ * R) ≤ inner ℝ c y := hobj_low y hyC
    have hlow : -(‖c‖ * R) - μ * ∑ i : Fin n, Real.log (slack A b y i) ≤ bar A b c μ y := by
      unfold bar
      linarith
    have hmul : -μ * Aexp ≤ -μ * ∑ i : Fin n, Real.log (slack A b y i) :=
      mul_le_mul_of_nonpos_left hsumle (by linarith : -μ ≤ 0)
    have hAδ : Aexp < Real.log δ + (nR - 1) * Real.log U := by
      simp only [Aexp]
      linarith
    have hstrict : -μ * (Real.log δ + (nR - 1) * Real.log U) < -μ * Aexp :=
      mul_lt_mul_of_neg_left hAδ (by linarith : -μ < 0)
    have hbound : E + μ ≤ -μ * (Real.log δ + (nR - 1) * Real.log U) := by
      have hlin : Real.log δ + (nR - 1) * Real.log U ≤ -E / μ - 1 := by
        linarith
      have hneg : -μ * (-E / μ - 1) ≤ -μ * (Real.log δ + (nR - 1) * Real.log U) :=
        mul_le_mul_of_nonpos_left hlin (by linarith : -μ ≤ 0)
      have hrewrite : -μ * (-E / μ - 1) = E + μ := by
        field_simp [hμ.ne']
        ring
      linarith
    have hE : E = bar A b c μ x₀ + ‖c‖ * R := rfl
    linarith
  refine ⟨x, hxS, ?_⟩
  rw [IsMinOn, IsMinFilter, Filter.Eventually, Filter.mem_principal]
  intro y hy
  by_cases hyK : y ∈ K
  · exact hxMin hyK
  · exact le_of_lt (hanchor.trans_lt (houtside y hy hyK))

theorem central_point : OMA.R_opg_continous_analogue_of_hirsch_conjecture_R2.H2 := by
  intro d n A b c R μ hbdd hne hμ
  obtain ⟨x, hx, hmin⟩ := exists_min A b c R μ hbdd hne hμ
  refine ⟨x, hx, ?_⟩
  set w : Space d := c + ∑ i : Fin n, (μ / (b i - inner ℝ (A i) x)) • A i with hw
  have hst := stationary A b c hx hmin w
  have hself : inner ℝ w w = inner ℝ c w + ∑ i : Fin n, (μ / slack A b x i) * inner ℝ (A i) w := by
    conv_lhs => rw [hw]
    rw [inner_add_left, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left]
    rfl
  rw [hst] at hself
  exact inner_self_eq_zero.mp hself

end HirschGen

theorem OMA.solution : OMA.R_opg_continous_analogue_of_hirsch_conjecture_R2.H2 :=
  HirschGen.central_point
