import OMAStatements.S_mo_160658
import Mathlib

open OMA.S_mo_160658

open MeasureTheory ProbabilityTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160658.main) := by
  classical
  intro h
  let p : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  let P := bernoulliMeasure (false,true) (true,false) p
  let F : Bool × Bool → Bool × ProbabilityMeasure Bool :=
    fun z => (z.1, diracProba (z.1 && z.2))
  let A : ℕ → Set Bool := fun n => if n = 0 then Set.univ else {true}
  have hJ : AnalyticSet (Set.range F) := analyticSet_range_of_polishSpace
    (continuous_of_discreteTopology : Continuous F)
  have hgen : MeasurableSpace.generateFrom (Set.range A) = Bool.instMeasurableSpace := by
    apply le_antisymm (MeasurableSpace.generateFrom_le (by intro s _; exact (Set.to_countable s).measurableSet))
    intro S hS
    have ht : MeasurableSet[MeasurableSpace.generateFrom (Set.range A)] ({true} : Set Bool) :=
      MeasurableSpace.measurableSet_generateFrom ⟨1, by simp [A]⟩
    by_cases h0 : false ∈ S <;> by_cases h1 : true ∈ S
    · have he : S = Set.univ := Set.ext fun b => by cases b <;> simp [h0, h1]
      rw [he]; exact @MeasurableSet.univ Bool (MeasurableSpace.generateFrom (Set.range A))
    · have he : S = ({true} : Set Bool)ᶜ := Set.ext fun b => by cases b <;> simp [h0, h1]
      rw [he]; exact ht.compl
    · have he : S = {true} := Set.ext fun b => by cases b <;> simp [h0, h1]
      rwa [he]
    · have he : S = ∅ := Set.ext fun b => by cases b <;> simp [h0, h1]
      rw [he]; exact @MeasurableSet.empty Bool (MeasurableSpace.generateFrom (Set.range A))
  have formula (S B : Set Bool) (q : Bool → ProbabilityMeasure Bool) :
      (∫ x in S, (q x).toMeasure.real B ∂P.map Prod.fst) =
      (if false ∈ S then (q false).toMeasure.real B else 0) / 2 +
      (if true ∈ S then (q true).toMeasure.real B else 0) / 2 := by
    rw [← integral_indicator (Set.to_countable S).measurableSet]
    simp only [P, map_bernoulliMeasure, integral_bernoulliMeasure, p, smul_eq_mul]
    by_cases h0 : false ∈ S <;> by_cases h1 : true ∈ S <;>
      simp [Set.indicator, h0, h1] <;> ring
  have hlocal (k : ℕ) : ∃ q : Bool → ProbabilityMeasure Bool, Universal q ∧
      (∀ x, (x, q x) ∈ Set.range F) ∧ Matches P q (A k) := by
    let q : Bool → ProbabilityMeasure Bool := fun x => diracProba (x && decide (k=0))
    refine ⟨q, ?_, ?_, ?_⟩
    · intro ν _
      letI : MeasurableSpace (ProbabilityMeasure Bool) := borel _
      exact (measurable_of_countable q).aemeasurable
    · intro x
      exact ⟨(x, decide (k=0)), rfl⟩
    · intro B hB
      rw [formula, show P = _ from rfl, bernoulliMeasure_real_apply p
        ((Set.to_countable _).measurableSet)]
      by_cases hk : k = 0 <;> by_cases hf : false ∈ B <;> by_cases ht : true ∈ B <;>
        norm_num [A, q, hk, hf, ht, Measure.real, diracProba, Set.indicator, p]
  obtain ⟨q, _, hq, hcond⟩ := h Bool Bool (Set.range F) P A hJ hgen hlocal
  obtain ⟨⟨s,t⟩, he⟩ := hq false
  have hs : s = false := congrArg Prod.fst he
  subst s
  have hq0 : q false = diracProba false := by simpa [F] using (congrArg Prod.snd he).symm
  have hc := hcond {false} (measurableSet_singleton _) {true} (measurableSet_singleton _)
  rw [formula, hq0] at hc
  simp [P, diracProba, Measure.real, Set.indicator, p] at hc
