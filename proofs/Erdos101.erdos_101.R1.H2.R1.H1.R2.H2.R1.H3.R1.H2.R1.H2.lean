import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
Each point a of S pins at most two points b with z on the line through a and b: otherwise
z, a and three such points b are five collinear points of S. Summing over a gives 2 * S.card.
-/

open EuclideanGeometry
open scoped BigOperators Classical

namespace Desk6Pinned

/-- For fixed z and a, at most two points b of S have z on line[a, b] (with a, b, z distinct). -/
theorem fiber_le (S : Finset ℝ²) (hS : NonCollinearFor 5 (S : Set ℝ²)) (z a : ℝ²)
    (hzS : z ∈ S) (haS : a ∈ S) :
    (S.filter (fun b => a ≠ b ∧ z ≠ a ∧ z ≠ b ∧ z ∈ line[ℝ, a, b])).card ≤ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨b₁, h₁, b₂, h₂, b₃, h₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hlt
  obtain ⟨hb₁S, ha1, hza, hz1, hl1⟩ := Finset.mem_filter.mp h₁
  obtain ⟨hb₂S, ha2, -, hz2, hl2⟩ := Finset.mem_filter.mp h₂
  obtain ⟨hb₃S, ha3, -, hz3, hl3⟩ := Finset.mem_filter.mp h₃
  have onLine : ∀ b : ℝ², z ∈ line[ℝ, a, b] → b ∈ line[ℝ, a, z] := by
    intro b hl
    have hcol : Collinear ℝ ({z, a, b} : Set ℝ²) := collinear_insert_of_mem_affineSpan_pair hl
    exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (Ne.symm hza)
  have hcol : Collinear ℝ ({b₁, b₂, b₃, a, z} : Set ℝ²) :=
    collinear_insert_insert_insert_of_mem_affineSpan_pair (onLine b₁ hl1) (onLine b₂ hl2)
      (onLine b₃ hl3)
  apply hS ({b₁, b₂, b₃, a, z} : Set ℝ²)
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · exact Set.toFinite _
  · rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_pair hza.symm]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨Ne.symm ha3, Ne.symm hz3⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨h23, Ne.symm ha2, Ne.symm hz2⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨h12, h13, Ne.symm ha1, Ne.symm hz1⟩
  · exact hcol

end Desk6Pinned

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1.H2
  intro S hS z hz
  rw [Finset.card_filter, Finset.sum_product]
  calc _ ≤ ∑ _a ∈ S, 2 := Finset.sum_le_sum fun a ha => ?_
    _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h := Desk6Pinned.fiber_le S hS z a hz ha
  rw [Finset.card_filter] at h
  exact h
