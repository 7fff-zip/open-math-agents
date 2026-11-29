import OMAStatements.S_mo_176635

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Proof_S_mo_176635

noncomputable def atomicMass (p : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ∑' x : ℝ, p.toMeasure {x}

noncomputable def atomicFraction (p : ProbabilityMeasure ℝ) : ℝ :=
  (atomicMass p).toReal

def atoms (p : ProbabilityMeasure ℝ) : Set ℝ :=
  {x | p.toMeasure {x} ≠ 0}

lemma atomicMass_le_one (p : ProbabilityMeasure ℝ) : atomicMass p ≤ 1 := by
  rw [atomicMass, ENNReal.tsum_eq_iSup_sum, iSup_le_iff]
  intro s
  rw [sum_measure_singleton, ← measure_univ (μ := p.toMeasure)]
  exact measure_mono (subset_univ _)

lemma atomicMass_eq_measure_atoms (p : ProbabilityMeasure ℝ) :
    atomicMass p = p.toMeasure (atoms p) := by
  have hcount : (atoms p).Countable :=
    Summable.countable_support_ennreal ((atomicMass_le_one p).trans_lt ENNReal.one_lt_top).ne
  have hsum : (∑' x : atoms p, p.toMeasure {(x : ℝ)}) = atomicMass p :=
    tsum_subtype_eq_of_support_subset (fun _ hx => hx)
  rw [← hsum]
  exact tsum_measure_preimage_singleton (μ := p.toMeasure) (f := id) hcount
    (fun x _ => (measurableSet_singleton x).preimage measurable_id)

lemma measurable_toMeasure : Measurable (ProbabilityMeasure.toMeasure (Ω := ℝ)) :=
  measurable_subtype_coe

noncomputable def probabilityKernel : Kernel (ProbabilityMeasure ℝ) ℝ where
  toFun := ProbabilityMeasure.toMeasure
  measurable' := measurable_toMeasure

instance : IsMarkovKernel probabilityKernel where
  isProbabilityMeasure p := inferInstanceAs (IsProbabilityMeasure p.toMeasure)

lemma measurable_singleton_mass :
    Measurable fun u : ProbabilityMeasure ℝ × ℝ => u.1.toMeasure {u.2} := by
  let diagonal : Set ((ProbabilityMeasure ℝ × ℝ) × ℝ) :=
    {v | v.1.2 = v.2}
  have hdiag : MeasurableSet diagonal :=
    measurableSet_eq_fun measurable_fst.snd measurable_snd
  have hsection (u : ProbabilityMeasure ℝ × ℝ) :
      Prod.mk u ⁻¹' diagonal = {u.2} := by
    ext x
    simp [diagonal, eq_comm]
  change Measurable fun u : ProbabilityMeasure ℝ × ℝ => probabilityKernel u.1 {u.2}
  simpa only [hsection, Kernel.comap_apply] using
    (Kernel.measurable_kernel_prodMk_left
      (κ := probabilityKernel.comap Prod.fst measurable_fst) hdiag)

lemma measurable_atomicFraction : Measurable atomicFraction := by
  have hset : MeasurableSet {u : ProbabilityMeasure ℝ × ℝ | u.1.toMeasure {u.2} ≠ 0} :=
    (measurableSet_eq_fun measurable_singleton_mass measurable_const).compl
  have hm : Measurable fun p : ProbabilityMeasure ℝ => p.toMeasure (atoms p) :=
    Kernel.measurable_kernel_prodMk_left (κ := probabilityKernel) hset
  unfold atomicFraction
  simp_rw [atomicMass_eq_measure_atoms]
  exact hm.ennreal_toReal

lemma atomicFraction_mem_Icc (p : ProbabilityMeasure ℝ) : atomicFraction p ∈ Icc 0 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  change (atomicMass p).toReal ≤ 1
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (atomicMass_le_one p)

lemma atomicFraction_mixture (w : ℕ → ℝ≥0∞) (p : ℕ → ProbabilityMeasure ℝ)
    (q : ProbabilityMeasure ℝ) (hw : (∑' n, w n) = 1)
    (hq : q.toMeasure = Measure.sum (fun n => w n • (p n).toMeasure)) :
    atomicFraction q = ∑' n, (w n).toReal * atomicFraction (p n) := by
  have hmass : atomicMass q = ∑' n, w n * atomicMass (p n) := by
    simp_rw [atomicMass, hq, Measure.sum_apply _ (measurableSet_singleton _),
      Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
  have hwfin (n : ℕ) : w n ≠ ∞ := by
    have h : w n ≤ 1 := hw ▸ ENNReal.le_tsum n
    exact (h.trans_lt ENNReal.one_lt_top).ne
  have hfin (n : ℕ) : w n * atomicMass (p n) ≠ ∞ :=
    ENNReal.mul_ne_top (hwfin n) ((atomicMass_le_one (p n)).trans_lt ENNReal.one_lt_top).ne
  simp only [atomicFraction, hmass, ENNReal.tsum_toReal_eq hfin, ENNReal.toReal_mul]

noncomputable def uniformUnit : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Icc (0 : ℝ) 1), ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    norm_num⟩⟩

lemma measurable_diracProba : Measurable (diracProba (X := ℝ)) :=
  Measure.measurable_dirac.subtype_mk

lemma atomicFraction_dirac (x : ℝ) : atomicFraction (diracProba x) = 1 := by
  have hx : x ∈ atoms (diracProba x) := by
    simp [atoms]
  rw [atomicFraction, atomicMass_eq_measure_atoms, diracProba_toMeasure_apply_of_mem hx,
    ENNReal.toReal_one]

lemma atomicFraction_uniform : atomicFraction uniformUnit = 0 := by
  have hzero (x : ℝ) : uniformUnit.toMeasure {x} = 0 := by
    have h := Measure.restrict_le_self (s := Icc (0 : ℝ) 1) (μ := volume)
    exact nonpos_iff_eq_zero.mp ((h {x}).trans_eq (measure_singleton x))
  simp [atomicFraction, atomicMass, hzero]

lemma uniform_dirac_barycenter :
    ∃ ν : ProbabilityMeasure (ProbabilityMeasure ℝ),
      ν.toMeasure.bind ProbabilityMeasure.toMeasure = uniformUnit.toMeasure ∧
      atomicFraction uniformUnit ≠ ∫ p, atomicFraction p ∂ν.toMeasure := by
  refine ⟨uniformUnit.map measurable_diracProba.aemeasurable, ?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, Measure.bind, Measure.map_map measurable_toMeasure
      measurable_diracProba]
    change Measure.bind uniformUnit.toMeasure Measure.dirac = uniformUnit.toMeasure
    exact Measure.bind_dirac
  · rw [ProbabilityMeasure.toMeasure_map,
      integral_map measurable_diracProba.aemeasurable measurable_atomicFraction.aestronglyMeasurable,
      atomicFraction_uniform]
    simp only [atomicFraction_dirac, integral_const, probReal_univ, one_smul]
    exact zero_ne_one

end Proof_S_mo_176635

theorem OMA.solution : type_of% @OMA.S_mo_176635.main := by
  open Proof_S_mo_176635 in
    obtain ⟨ν, hbind, hne⟩ := uniform_dirac_barycenter
    exact ⟨atomicFraction, measurable_atomicFraction, atomicFraction_mem_Icc,
      atomicFraction_mixture, ν, uniformUnit, hbind, hne⟩
