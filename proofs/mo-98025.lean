import OMAStatements.S_mo_98025
import Mathlib

open scoped Matrix

private theorem main :
    ∀ B : ℝ, ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      (∀ i j, 0 < A i j) ∧ (∀ i, 0 < v i) ∧ A *ᵥ v = v ∧
      v 1 ≤ v 0 ∧ B < v 0 / v 1 ∧
      (∀ (z : ℂ) (w : Fin 2 → ℂ), w ≠ 0 →
        A.map (algebraMap ℝ ℂ) *ᵥ w = z • w → z = 0 ∨ z = 1) := by
  intro B
  let m : ℝ := max 1 B + 1
  have hm : 0 < m := by
    have h : (1 : ℝ) ≤ max 1 B := le_max_left _ _
    linarith
  have hm₁ : 1 ≤ m := by
    have h : (1 : ℝ) ≤ max 1 B := le_max_left _ _
    linarith
  have hmB : B < m := by
    have h : B ≤ max 1 B := le_max_right _ _
    linarith
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, m / 2; 1 / (2 * m), 1 / 2]
  let v : Fin 2 → ℝ := ![m, 1]
  refine ⟨A, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> positivity
  · intro i
    fin_cases i <;> simp [v, hm]
  · funext i
    fin_cases i <;> simp [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp <;> ring
  · simpa [v] using hm₁
  · simpa [v] using hmB
  · intro z w hw hz
    have hA : A * A = A := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp <;> ring
    let M := A.map (algebraMap ℝ ℂ)
    have hM : M * M = M := by
      change A.map _ * A.map _ = A.map (algebraMap ℝ ℂ)
      rw [← Matrix.map_mul, hA]
    change M *ᵥ w = z • w at hz
    have hzz : z ^ 2 • w = z • w := calc
      z ^ 2 • w = M *ᵥ (M *ᵥ w) := by
        rw [hz, Matrix.mulVec_smul, hz, smul_smul, pow_two]
      _ = z • w := by rw [Matrix.mulVec_mulVec, hM, hz]
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      contrapose! hw
      exact funext hw
    have h : z ^ 2 = z :=
      mul_right_cancel₀ hi (by simpa using congrFun hzz i)
    rcases mul_eq_zero.mp (show z * (z - 1) = 0 by linear_combination h) with h₀ | h₁
    · exact Or.inl h₀
    · exact Or.inr (sub_eq_zero.mp h₁)

theorem OMA.solution : type_of% @OMA.S_mo_98025.main := main
