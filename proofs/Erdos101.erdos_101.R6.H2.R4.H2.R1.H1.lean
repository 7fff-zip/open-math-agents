import OMAReductions.R_Erdos101_erdos_101_R6_H2_R4_H2_R1
import Mathlib
namespace OMAProof70363H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R6_H2_R4_H2_R1.H1 := by
  intro A Q B D _hBA hcap hsum
  have hfib : ∑ q ∈ Q, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card =
      ∑ k ∈ Finset.range 5, (Q.filter (fun q =>
        (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card = k)).card * k := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Q) (t := Finset.range 5)
      (g := fun q => (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card)
      (fun q hq => Finset.mem_range.mpr (Nat.lt_succ_of_le (hcap q hq)))]
    apply Finset.sum_congr rfl
    intro k _
    exact Finset.sum_const_nat (fun q hq => (Finset.mem_filter.mp hq).2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hfib
  rw [hfib] at hsum
  by_cases h1 : B.card * D ≤ 4 * (1 * (Q.filter (fun q =>
      (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card = 1)).card)
  · exact ⟨1, _, le_refl _, by norm_num, Finset.filter_subset _ _, h1,
      fun q hq => (Finset.mem_filter.mp hq).2⟩
  by_cases h2 : B.card * D ≤ 4 * (2 * (Q.filter (fun q =>
      (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card = 2)).card)
  · exact ⟨2, _, by norm_num, by norm_num, Finset.filter_subset _ _, h2,
      fun q hq => (Finset.mem_filter.mp hq).2⟩
  by_cases h3 : B.card * D ≤ 4 * (3 * (Q.filter (fun q =>
      (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card = 3)).card)
  · exact ⟨3, _, by norm_num, by norm_num, Finset.filter_subset _ _, h3,
      fun q hq => (Finset.mem_filter.mp hq).2⟩
  refine ⟨4, _, by norm_num, le_refl _, Finset.filter_subset _ _, ?_,
    fun q hq => (Finset.mem_filter.mp hq).2⟩
  omega

end OMAProof70363H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R4_H2_R1.H1 := OMAProof70363H1.main
