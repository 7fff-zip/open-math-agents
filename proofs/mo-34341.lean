import OMAStatements.S_mo_34341

open Matrix OMA.S_mo_34341
open scoped BigOperators

private lemma quadratic_form {n : ℕ} (d w z : Fin n → ℝ) :
    quadratic (diagonal d - vecMulVec w w) z =
      (∑ i, d i * z i ^ 2) - (w ⬝ᵥ z) ^ 2 := by
  have houter : vecMulVec w w *ᵥ z = (w ⬝ᵥ z) • w := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [quadratic, Matrix.sub_mulVec, dotProduct_sub, houter, dotProduct_smul,
    dotProduct_comm z w, smul_eq_mul, pow_two]
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem OMA.solution : type_of% @OMA.S_mo_34341.main := by
  intro n d w x hd hw hw₀ hx hx₀ π
  rw [quadratic_form, quadratic_form]
  have hsquare : Monotone (fun i => x i ^ 2) :=
    fun i _ hij => pow_le_pow_left₀ (hx₀ i) (hx hij) 2
  have hdmin : (∑ i, d i * x i^2) ≤ ∑ i, d i * x (π i)^2 :=
    (hd.antivary hsquare).sum_mul_le_sum_mul_comp_perm (σ := π)
  have hwmax : w ⬝ᵥ (x ∘ π) ≤ w ⬝ᵥ x :=
    (hw.monovary hx).sum_mul_comp_perm_le_sum_mul (σ := π)
  have hnonneg : 0 ≤ w ⬝ᵥ (x ∘ π) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (hx₀ (π i))
  exact sub_le_sub hdmin (pow_le_pow_left₀ hnonneg hwmax 2)
