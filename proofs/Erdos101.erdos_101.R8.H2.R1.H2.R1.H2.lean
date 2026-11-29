import OMAReductions.R_Erdos101_erdos_101_R8_H2_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R8.H2.R1.H2.R1.H2: two facts about lines u 0 x + u 1 y = 1. First, two
-- distinct points determine u: if u and v both vanish on p1 and p2 after subtracting 1, then u - v is
-- orthogonal to p1 and p2, which forces u = v unless p1 and p2 are proportional, and proportional
-- points on such a line coincide. Second, the lines of U' parallel to a given one are pairwise
-- disjoint (parallel u, v with a common point p satisfy u = v), each carries four points of Pstar,
-- so four times their number is at most |Pstar|.

namespace OMAStepE101Pencil

open Finset

theorem two_points (p1 p2 u v : EuclideanSpace ℝ (Fin 2)) (hne : p1 ≠ p2)
    (h1 : u 0 * p1 0 + u 1 * p1 1 = 1) (h2 : u 0 * p2 0 + u 1 * p2 1 = 1)
    (h3 : v 0 * p1 0 + v 1 * p1 1 = 1) (h4 : v 0 * p2 0 + v 1 * p2 1 = 1) : u = v := by
  by_cases hdet : p1 0 * p2 1 - p1 1 * p2 0 = 0
  · exfalso
    apply hne
    have ex : p2 0 - p1 0 = 0 := by
      linear_combination (-(p2 0)) * h1 + p1 0 * h2 - u 1 * hdet
    have ey : p2 1 - p1 1 = 0 := by
      linear_combination (-(p2 1)) * h1 + p1 1 * h2 + u 0 * hdet
    refine PiLp.ext ?_
    intro i
    fin_cases i
    · show p1 0 = p2 0
      linarith
    · show p1 1 = p2 1
      linarith
  · have hx : (u 0 - v 0) * (p1 0 * p2 1 - p1 1 * p2 0) = 0 := by
      linear_combination p2 1 * h1 - p2 1 * h3 - p1 1 * h2 + p1 1 * h4
    have hy : (u 1 - v 1) * (p1 0 * p2 1 - p1 1 * p2 0) = 0 := by
      linear_combination p1 0 * h2 - p1 0 * h4 - p2 0 * h1 + p2 0 * h3
    have hx' := (mul_eq_zero.mp hx).resolve_right hdet
    have hy' := (mul_eq_zero.mp hy).resolve_right hdet
    refine PiLp.ext ?_
    intro i
    fin_cases i
    · show u 0 = v 0
      linarith
    · show u 1 = v 1
      linarith

theorem parallel_eq (u0 u v p : EuclideanSpace ℝ (Fin 2)) (hu0 : u0 ≠ 0)
    (hpu : u0 0 * u 1 - u0 1 * u 0 = 0) (hpv : u0 0 * v 1 - u0 1 * v 0 = 0)
    (hu : u 0 * p 0 + u 1 * p 1 = 1) (hv : v 0 * p 0 + v 1 * p 1 = 1) : u = v := by
  have hcross : u 0 * v 1 - u 1 * v 0 = 0 := by
    by_cases h0 : u0 0 = 0
    · have h1 : u0 1 ≠ 0 := by
        intro h1
        apply hu0
        refine PiLp.ext ?_
        intro i
        fin_cases i
        · exact h0
        · exact h1
      have e : u0 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination u 1 * hpv - v 1 * hpu
      exact (mul_eq_zero.mp e).resolve_left h1
    · have e : u0 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by
        linear_combination u 0 * hpv - v 0 * hpu
      exact (mul_eq_zero.mp e).resolve_left h0
  have ex : u 0 - v 0 = 0 := by
    linear_combination v 0 * hu - u 0 * hv + p 1 * hcross
  have ey : u 1 - v 1 = 0 := by
    linear_combination v 1 * hu - u 1 * hv - p 0 * hcross
  refine PiLp.ext ?_
  intro i
  fin_cases i
  · show u 0 = v 0
    linarith
  · show u 1 = v 1
    linarith

end OMAStepE101Pencil

open Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R1_H2_R1.H2 := by
  intro Pstar U' _ _ hU'
  refine ⟨fun p1 p2 u v hne h1 h2 h3 h4 => OMAStepE101Pencil.two_points p1 p2 u v hne h1 h2 h3 h4,
    fun u0 hu0 => ?_⟩
  have hu0ne := (hU' u0 hu0).1
  have hdisj : ((U'.filter (fun u => u0 0 * u 1 - u0 1 * u 0 = 0) :
      Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint
      (fun u => Pstar.filter (fun p => u 0 * p 0 + u 1 * p 1 = 1)) := by
    intro u hu v hv huv
    rw [Function.onFun, disjoint_left]
    intro p hpu hpv
    have hu' := mem_filter.mp (mem_coe.mp hu)
    have hv' := mem_filter.mp (mem_coe.mp hv)
    exact huv (OMAStepE101Pencil.parallel_eq u0 u v p hu0ne hu'.2 hv'.2
      (mem_filter.mp hpu).2 (mem_filter.mp hpv).2)
  calc 4 * (U'.filter (fun u => u0 0 * u 1 - u0 1 * u 0 = 0)).card
      = ∑ u ∈ U'.filter (fun u => u0 0 * u 1 - u0 1 * u 0 = 0),
          (Pstar.filter (fun p => u 0 * p 0 + u 1 * p 1 = 1)).card := by
        rw [sum_congr rfl (fun u hu => (hU' u (mem_filter.mp hu).1).2), sum_const, smul_eq_mul,
          mul_comm]
    _ = ((U'.filter (fun u => u0 0 * u 1 - u0 1 * u 0 = 0)).biUnion
          (fun u => Pstar.filter (fun p => u 0 * p 0 + u 1 * p 1 = 1))).card :=
        (card_biUnion hdisj).symm
    _ ≤ Pstar.card := card_le_card (biUnion_subset.mpr (fun u _ => filter_subset _ _))
