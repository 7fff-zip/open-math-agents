import OMAStatements.S_mo_507320
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Filter Topology OMA.S_mo_507320

/- The Jacobian of (x⁴,y⁴,xy) has rank two off the origin. Expressing the
   differential of x²y in that Jacobian module would make the difference
   of the first two coefficients equal to 1/(4x) along the diagonal. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507320.main) := by
  intro h
  let f : Fin 3 → Point → ℂ := ![fun z => z.1 ^ 4, fun z => z.2 ^ 4, fun z => z.1 * z.2]
  let g : Point → ℂ := fun z => z.1 ^ 2 * z.2
  have ax : AnalyticAt ℂ (fun z : Point => z.1) 0 :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have ay : AnalyticAt ℂ (fun z : Point => z.2) 0 :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  have af (i : Fin 3) : AnalyticAt ℂ (f i) 0 := by
    fin_cases i
    · exact ax.pow _
    · exact ay.pow _
    · exact ax.mul ay
  have ag : AnalyticAt ℂ g 0 := (ax.pow 2).mul ay
  have zeros : ∀ᶠ z in 𝓝 (0 : Point), ((∀ i, f i z = 0) ↔ z = 0) := by
    filter_upwards [] with z
    constructor
    · intro hz
      have hx : z.1 ^ 4 = 0 := hz 0
      have hy : z.2 ^ 4 = 0 := hz 1
      exact Prod.ext ((pow_eq_zero_iff (by decide : 4 ≠ 0)).mp hx)
        ((pow_eq_zero_iff (by decide : 4 ≠ 0)).mp hy)
    · rintro rfl i
      fin_cases i <;> simp [f]
  have df0 (z : Point) : differential (f 0) z = (4 * z.1 ^ 3, 0) := by
    simp [differential, f]
  have df1 (z : Point) : differential (f 1) z = (0, 4 * z.2 ^ 3) := by
    simp [differential, f]
  have df2 (z : Point) : differential (f 2) z = (z.2, z.1) := by
    simp [differential, f, deriv_id'']
  have dg (z : Point) : differential g z = (2 * z.1 * z.2, z.1 ^ 2) := by
    simp [differential, g, deriv_id'']
  have rank : ∀ᶠ z in 𝓝 (0 : Point), z ≠ 0 →
      ∀ v : Point, ∃ c : Fin 3 → ℂ, ∑ i, c i • differential (f i) z = v := by
    filter_upwards [] with z hz v
    by_cases hx : z.1 = 0
    · have hy : z.2 ≠ 0 := fun he => hz (Prod.ext hx he)
      refine ⟨![0, v.2 / (4 * z.2 ^ 3), v.1 / z.2], ?_⟩
      apply Prod.ext <;> simp [Fin.sum_univ_three, df0, df1, df2, hx] <;> field_simp
    · by_cases hy : z.2 = 0
      · refine ⟨![v.1 / (4 * z.1 ^ 3), 0, v.2 / z.1], ?_⟩
        apply Prod.ext <;> simp [Fin.sum_univ_three, df0, df1, df2, hy] <;> field_simp
      · refine ⟨![v.1 / (4 * z.1 ^ 3), v.2 / (4 * z.2 ^ 3), 0], ?_⟩
        apply Prod.ext <;> simp [Fin.sum_univ_three, df0, df1, df2] <;> field_simp
  have hg : InGermIdeal f g := by
    refine ⟨![fun _ => 0, fun _ => 0, fun z => z.1], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact analyticAt_const
      · exact analyticAt_const
      · exact ax
    · filter_upwards [] with z
      simp [g, f, Fin.sum_univ_three]
      ring
  obtain ⟨a, ha, hrep⟩ := (h 3 f af zeros).mpr rank g ag hg
  let diag (z : ℂ) : Point := (z, z)
  have contDiag : ContinuousAt diag 0 := continuousAt_id.prodMk continuousAt_id
  have hline : ∀ᶠ z in 𝓝 (0 : ℂ),
      differential g (diag z) = ∑ i, a i (diag z) • differential (f i) (diag z) :=
    contDiag.tendsto.eventually hrep
  have ha_diag (i : Fin 3) : ContinuousAt (fun z => a i (diag z)) 0 := by
    have hai : ContinuousAt (a i) (diag 0) := (ha i).continuousAt
    exact hai.comp contDiag
  let q (z : ℂ) : ℂ := 4 * z * (a 0 (diag z) - a 1 (diag z))
  have hq : ContinuousAt q 0 := (continuousAt_const.mul continuousAt_id).mul ((ha_diag 0).sub (ha_diag 1))
  have zlim : Tendsto q (𝓝 (0 : ℂ)) (𝓝 0) := by simpa [q] using hq.tendsto
  have q_one : ∀ᶠ z in 𝓝[≠] (0 : ℂ), q z = 1 := by
    filter_upwards [hline.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z he hne
    have hz : z ≠ 0 := hne
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    simp [Fin.sum_univ_three, dg, df0, df1, df2, diag] at he1 he2
    apply mul_left_cancel₀ (pow_ne_zero 2 hz)
    dsimp [q, diag]
    linear_combination he2 - he1
  have olim : Tendsto q (𝓝[≠] (0 : ℂ)) (𝓝 1) :=
    tendsto_const_nhds.congr' (q_one.mono fun _ he => he.symm)
  exact zero_ne_one (tendsto_nhds_unique (zlim.mono_left nhdsWithin_le_nhds) olim)
