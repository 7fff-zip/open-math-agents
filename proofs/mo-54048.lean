import OMAStatements.S_mo_54048
import Mathlib

open MeasureTheory OMA.S_mo_54048

theorem OMA.solution : type_of% @OMA.S_mo_54048.main := by
  intro Ω _ C hC
  classical
  have dir (x : Ω) : feasible C (Measure.dirac x) := by
    refine ⟨inferInstance, ?_⟩
    intro p hp
    obtain ⟨ha,hb⟩ := hC p hp
    by_cases hx : x ∈ p.1 <;> by_cases hy : x ∈ p.2 <;>
      simp [Measure.dirac_apply', ha, hb, ha.inter hb, hx, hy, Set.indicator]
  have single (A : Set Ω) (hA : MeasurableSet A) :
      (∀ μ ν : Measure Ω, feasible C μ → feasible C ν → μ A = ν A) ↔
        A = ∅ ∨ A = Set.univ := by
    constructor
    · intro agree
      by_contra! h
      obtain ⟨x,hx⟩ := h.1
      obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr h.2
      have diff := agree _ _ (dir x) (dir y)
      simp [Measure.dirac_apply', hA, Set.indicator, hx, show y ∉ A from hy] at diff
    · intro h μ ν hm hn
      let := hm.1
      let := hn.1
      rcases h with rfl | rfl <;> simp
  refine ⟨⟨?_, ?_⟩, single⟩
  · rintro ⟨μ,hm,unique⟩
    let := hm.1
    refine ⟨nonempty_of_isProbabilityMeasure μ, ?_⟩
    intro A hA
    apply (single A hA).mp
    intro ν ρ hν hρ
    rw [unique ν hν, unique ρ hρ]
  · rintro ⟨⟨x⟩,trivialSets⟩
    refine ⟨Measure.dirac x, dir x, ?_⟩
    intro μ hμ
    apply Measure.ext
    intro A hA
    exact (single A hA).mpr (trivialSets A hA) _ _ hμ (dir x)
