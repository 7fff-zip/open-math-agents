import OMAStatements.S_mo_383109
import Mathlib

open scoped BigOperators

namespace OMA.MO383109

open OMA.S_mo_383109

private theorem main : (∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (p x : Fin n → ℝ),
    minimizes f p → x ∈ cube n → penalty p < penalty x →
    regularized f p < regularized f x) ∧
  (∀ i : Fin 2, ¬ ConvexOn ℝ (cube 2) (exampleCost i) ∧
    (∀ x, minimizes (exampleCost i) x ↔ x = 1) ∧
    (∀ x, minimizes (regularized (exampleCost i)) x ↔ x = exampleOptimum i)) := by
  constructor
  · intro n f p x hp hx hnorm
    exact add_lt_add_of_le_of_lt (hp.2 x hx) hnorm
  · intro i
    have hrev : i.rev ≠ i := by fin_cases i <;> decide
    have hcoord (j : Fin 2) : j = i ∨ j = i.rev := by
      fin_cases i <;> fin_cases j <;> decide
    have hcost (x : Fin 2 → ℝ) :
        exampleCost i x = -(x i * x i.rev) - x i := by
      fin_cases i <;> norm_num [exampleCost, Fin.rev] <;> ring
    have henergy (x : Fin 2 → ℝ) :
        penalty x = (x i)^2 + (x i.rev)^2 := by
      fin_cases i <;> norm_num [penalty, Fin.sum_univ_two, Fin.rev] <;> ring
    have hzero : (0 : Fin 2 → ℝ) ∈ cube 2 := by
      exact ⟨le_rfl, zero_le_one⟩
    have hone : (1 : Fin 2 → ℝ) ∈ cube 2 := by
      exact ⟨zero_le_one, le_rfl⟩
    have hmin : exampleCost i 1 = -2 := by norm_num [exampleCost]
    have hprod (x : Fin 2 → ℝ) (hx : x ∈ cube 2) : x i * x i.rev ≤ x i := by
      simpa using mul_le_mul_of_nonneg_left (hx.2 i.rev) (hx.1 i)
    have hbound (x : Fin 2 → ℝ) (hx : x ∈ cube 2) : -2 ≤ exampleCost i x := by
      rw [hcost]
      have hxi : x i ≤ 1 := hx.2 i
      linarith [hprod x hx, hxi]
    let z := exampleOptimum i
    have hz₁ : z i = 2 / 3 := by simp [z, exampleOptimum]
    have hz₂ : z i.rev = 1 / 3 := by simp [z, exampleOptimum, hrev]
    have hz : z ∈ cube 2 := by
      constructor <;> intro j <;> rcases hcoord j with rfl | rfl <;>
        norm_num [hz₁, hz₂]
    have hshape (x : Fin 2 → ℝ) :
        regularized (exampleCost i) x + 1 / 3 =
          (((x i - 2 / 3) - (x i.rev - 1 / 3))^2 +
            (x i - 2 / 3)^2 + (x i.rev - 1 / 3)^2) / 2 := by
      unfold regularized
      rw [hcost, henergy]
      ring
    have hzmin : regularized (exampleCost i) z = -1 / 3 := by
      have hh := hshape z
      rw [hz₁, hz₂] at hh
      norm_num at hh
      linarith
    refine ⟨?_, ?_, ?_⟩
    · intro hconvex
      have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
      have hh := hconvex.2 hzero hone hhalf hhalf (by norm_num)
      norm_num [exampleCost, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hh
    · intro x
      constructor
      · intro hx
        have hh := hx.2 1 hone
        rw [hmin, hcost] at hh
        have hi : x i ≤ 1 := hx.1.2 i
        have hother : x i.rev ≤ 1 := hx.1.2 i.rev
        have hx₁ : x i = 1 := by linarith [hprod x hx.1, hi]
        have hx₂ : x i.rev = 1 := by
          rw [hx₁, one_mul] at hh
          linarith
        funext j
        rcases hcoord j with rfl | rfl
        · simpa using hx₁
        · simpa using hx₂
      · rintro rfl
        exact ⟨hone, fun y hy => hmin.symm ▸ hbound y hy⟩
    · intro x
      constructor
      · intro hx
        have hh := hx.2 z hz
        rw [hzmin] at hh
        have he := hshape x
        have hleft : (x i - 2 / 3)^2 ≤ 0 := by
          nlinarith [sq_nonneg ((x i - 2 / 3) - (x i.rev - 1 / 3)),
            sq_nonneg (x i.rev - 1 / 3)]
        have hright : (x i.rev - 1 / 3)^2 ≤ 0 := by
          nlinarith [sq_nonneg ((x i - 2 / 3) - (x i.rev - 1 / 3)),
            sq_nonneg (x i - 2 / 3)]
        have hx₁ : x i = 2 / 3 := by nlinarith
        have hx₂ : x i.rev = 1 / 3 := by nlinarith
        funext j
        rcases hcoord j with rfl | rfl
        · exact hx₁.trans hz₁.symm
        · exact hx₂.trans hz₂.symm
      · intro hx
        change x = z at hx
        subst x
        refine ⟨hz, ?_⟩
        intro y _
        rw [hzmin]
        have he := hshape y
        nlinarith [sq_nonneg ((y i - 2 / 3) - (y i.rev - 1 / 3)),
          sq_nonneg (y i - 2 / 3), sq_nonneg (y i.rev - 1 / 3)]

end OMA.MO383109

theorem OMA.solution : type_of% @OMA.S_mo_383109.main := OMA.MO383109.main
