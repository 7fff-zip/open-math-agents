import OMAStatements.S_mo_200503
import Mathlib

open OMA.S_mo_200503

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_200503.main := by
  classical
  intro Ω _ μ _ X l u hI hD hb p a t ε hε
  dsimp only
  let m := ∫ ω, X 0 ω ∂μ
  let j : Fin p → ℤ := fun i => t - (i.val : ℤ) - 1
  let Y : Ω → ℝ := fun ω => ∑ i, a i * X (j i) ω
  let Z : Ω → ℝ := fun ω => ∑ i, a i * (X (j i) ω - m)
  let c : Fin p → NNReal := fun i => ⟨(a i)^2, sq_nonneg _⟩ * (‖u-l‖₊ / 2)^2
  have hji : Function.Injective j := by
    intro x y h
    apply Fin.ext
    dsimp [j] at h
    omega
  have hind := (hI.precomp hji).comp (fun i z => a i * (z - m)) (fun _ => by fun_prop)
  have hsub (i : Fin p) : HasSubgaussianMGF (fun ω => a i * (X (j i) ω - m)) (c i) μ := by
    have h := (hasSubgaussianMGF_of_mem_Icc (hD (j i)).aemeasurable_fst (hb (j i))).const_mul (a i)
    simpa only [(hD (j i)).integral_eq, c, m] using h
  have hZ : HasSubgaussianMGF Z (∑ i, c i) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hind (fun i _ => hsub i)
  have hcalc : ((∑ i, c i : NNReal) : ℝ) =
      (∑ i, (a i)^2) * ((u-l)^2 / 4) := by
    rw [NNReal.coe_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    change (a i)^2 * (‖u-l‖ / 2)^2 = (a i)^2 * ((u-l)^2/4)
    rw [Real.norm_eq_abs, div_pow, sq_abs]
    norm_num
  have hexp : -ε^2 / (2 * ((∑ i, c i : NNReal) : ℝ)) =
      -2 * ε^2 / ((u-l)^2 * ∑ i, (a i)^2) := by
    rw [hcalc, show 2 * ((∑ i, (a i)^2) * ((u-l)^2 / 4)) = ((u-l)^2 * ∑ i, (a i)^2) / 2 by ring,
      div_div_eq_mul_div]
    ring
  have decomp (ω : Ω) : Y ω - m = Z ω + ((∑ i, a i)-1)*m := by
    simp [Y, Z, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, sub_mul]
  let U := {ω | ε ≤ Z ω}
  let D := {ω | ε ≤ -Z ω}
  have hinc : {ω | ε + |((∑ i, a i) - 1) * m| ≤ |Y ω - m|} ⊆ U ∪ D := by
    intro ω h
    change ε + _ ≤ |Y ω - m| at h
    rw [decomp] at h
    have h' : ε ≤ |Z ω| := by linarith [abs_add_le (Z ω) (((∑ i, a i)-1)*m)]
    exact le_max_iff.mp (by simpa [abs_eq_max_neg] using h')
  calc
    _ ≤ μ.real (U ∪ D) := measureReal_mono hinc
    _ ≤ μ.real U + μ.real D := measureReal_union_le _ _
    _ ≤ _ := by
      have hu := hZ.measure_ge_le hε
      have hd := hZ.neg.measure_ge_le hε
      rw [hexp] at hu hd
      change μ.real U ≤ _ at hu
      change μ.real D ≤ _ at hd
      linarith
