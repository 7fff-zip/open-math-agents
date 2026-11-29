import OMAStatements.S_mo_222905
import Mathlib

open MeasureTheory
open scoped BigOperators

namespace OMA.MO222905

open OMA.S_mo_222905

private theorem min_le {I : Type} [Fintype I] [Nonempty I] (c : I → ℝ) (i : I) :
    minimumCost c ≤ c i :=
  Finset.inf'_le c (Finset.mem_univ i)

private theorem min_attained {I : Type} [Fintype I] [Nonempty I] (c : I → ℝ) :
    ∃ i, minimumCost c = c i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c
  exact ⟨i, hi⟩

private theorem integrable_min_family {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (c : I → Ω → ℝ) (s : Finset I) (hs : s.Nonempty)
    (hc : ∀ i ∈ s, Integrable (c i) μ) :
    Integrable (fun ω => s.inf' hs (fun i => c i ω)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    by_cases h : s.Nonempty
    · have hᵢ := hc i (Finset.mem_insert_self i s)
      have hs' := ih h (fun j hj => hc j (Finset.mem_insert_of_mem hj))
      have hmin := hᵢ.inf hs'
      change Integrable (fun ω => min (c i ω) (s.inf' h (fun j => c j ω))) μ at hmin
      simpa only [Finset.inf'_insert h] using hmin
    · have hs' := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      simpa using hc i (Finset.mem_singleton_self i)

private theorem main : ∀ (Ω I : Type) [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cost : I → Ω → ℝ),
    (∀ i, Integrable (cost i) μ) →
    let expected := fun i => ∫ ω, cost i ω ∂μ
    let realized := fun ω => minimumCost (fun i => cost i ω)
    let d₁ := ∫ ω, realized ω ∂μ
    let d₂ := minimumCost expected
    0 ≤ d₂ - d₁ ∧
      d₂ - d₁ ≤ ∑ i, ∫ ω, |cost i ω - expected i| ∂μ ∧
      (d₁ = d₂ ↔ ∃ i, cost i =ᵐ[μ] realized) := by
  classical
  intro Ω I _ _ _ μ _ cost hcost
  dsimp only
  let expected (i : I) := ∫ ω, cost i ω ∂μ
  let realized (ω : Ω) := minimumCost (fun i => cost i ω)
  let d₁ := ∫ ω, realized ω ∂μ
  let d₂ := minimumCost expected
  change 0 ≤ d₂ - d₁ ∧ d₂ - d₁ ≤ ∑ i, ∫ ω, |cost i ω - expected i| ∂μ ∧
    (d₁ = d₂ ↔ ∃ i, cost i =ᵐ[μ] realized)
  have hrealized : Integrable realized μ :=
    integrable_min_family cost Finset.univ Finset.univ_nonempty (fun i _ => hcost i)
  have hre_le (i : I) (ω : Ω) : realized ω ≤ cost i ω := min_le _ i
  obtain ⟨best, hbest⟩ := min_attained expected
  have hlower : d₁ ≤ d₂ := by
    change _ ≤ minimumCost expected
    rw [hbest]
    exact integral_mono hrealized (hcost best) (hre_le best)
  refine ⟨sub_nonneg.mpr hlower, ?_, ?_⟩
  · have hdev (i : I) : Integrable (fun ω => |cost i ω - expected i|) μ :=
      ((hcost i).sub (integrable_const _)).abs
    have hpoint (ω : Ω) : d₂ - realized ω ≤ ∑ i, |cost i ω - expected i| := by
      obtain ⟨i, hi⟩ := min_attained (fun i => cost i ω)
      change realized ω = cost i ω at hi
      calc
        _ ≤ expected i - cost i ω := by rw [hi]; exact sub_le_sub_right (min_le _ i) _
        _ ≤ |cost i ω - expected i| := by linarith [neg_le_abs (cost i ω - expected i)]
        _ ≤ _ := Finset.single_le_sum (fun j _ => abs_nonneg (cost j ω - expected j))
          (Finset.mem_univ i)
    have h := integral_mono ((integrable_const d₂).sub hrealized)
      (integrable_finsetSum Finset.univ (fun i _ => hdev i)) hpoint
    change (∫ ω, d₂ - realized ω ∂μ) ≤ ∫ ω, ∑ i, |cost i ω - expected i| ∂μ at h
    rw [integral_sub (integrable_const d₂) hrealized,
      integral_finsetSum Finset.univ (fun i _ => hdev i)] at h
    simpa [integral_const, d₁] using h
  · constructor
    · intro hEq
      refine ⟨best, ?_⟩
      have hIntegral : (∫ ω, cost best ω - realized ω ∂μ) = 0 := by
        rw [integral_sub (hcost best) hrealized]
        change expected best - d₁ = 0
        rw [hEq, show d₂ = expected best from hbest, sub_self]
      have hz := (integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.mpr (hre_le best ω))
        ((hcost best).sub hrealized)).mp hIntegral
      exact hz.mono (fun ω hw => sub_eq_zero.mp hw)
    · rintro ⟨i, hi⟩
      have he : expected i = d₁ := integral_congr_ae hi
      exact hlower.antisymm ((min_le expected i).trans_eq he)

end OMA.MO222905

theorem OMA.solution : type_of% @OMA.S_mo_222905.main := OMA.MO222905.main
