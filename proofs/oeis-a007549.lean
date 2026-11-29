import OMAStatements.S_oeis_a007549

/-!
# oeis-a007549: Bala's operator formula

Put `B = E₁ - 1`, so `B(0) = 0`, `E₁ = (1 + y) ∘ B` and, by uniqueness for `F' = E₁' F`,
`F(0) = 1`, `E₂ = exp ∘ B`. The chain rule (`PowerSeries.derivative_subst`) gives, for every `g`,
`(g ∘ B)' = (g' ∘ B) · B' = (g' ∘ B) · A' · E₁ = (g' ∘ B) · (exp ∘ B) · ((1 + y) ∘ B) = (D g) ∘ B`
with `D = exp · (1 + y) · d/dy`. Iterating, `A⁽ⁿ⁾ = (E₂)⁽ⁿ⁻¹⁾ = (Dⁿ⁻¹ exp) ∘ B`, and taking constant
terms (`B(0) = 0`) gives `n! aₙ = (Dⁿ⁻¹ exp)(0)`.
-/

-- Problem: OEIS A007549, Bala's operator formula
-- Credit: @SulkBash

open PowerSeries

namespace A007549

lemma deriv_exp : d⁄dX ℚ OMA.S_oeis_a007549.expSeries = OMA.S_oeis_a007549.expSeries := by
  ext n
  simp only [OMA.S_oeis_a007549.expSeries, coeff_derivative, coeff_mk]
  rw [Nat.factorial_succ]
  push_cast
  field_simp

lemma ode_unique {h F G : ℚ⟦X⟧} (hF : d⁄dX ℚ F = h * F) (hG : d⁄dX ℚ G = h * G)
    (hF0 : constantCoeff F = 1) (hG0 : constantCoeff G = 1) : F = G := by
  have hG0' : constantCoeff G ≠ 0 := by rw [hG0]; norm_num
  have hGG : G⁻¹ * G = 1 := PowerSeries.inv_mul_cancel G hG0'
  have hK : d⁄dX ℚ (F * G⁻¹) = d⁄dX ℚ (1 : ℚ⟦X⟧) := by
    rw [Derivation.leibniz, derivative_inv', hF, hG, Derivation.map_one_eq_zero, smul_eq_mul,
      smul_eq_mul]
    linear_combination (-(F * h * G⁻¹)) * hGG
  have hc : constantCoeff (F * G⁻¹) = constantCoeff (1 : ℚ⟦X⟧) := by
    rw [map_mul, constantCoeff_inv, hF0, hG0, map_one]
    norm_num
  have h1 : F * G⁻¹ = 1 := derivative.ext hK hc
  calc F = F * (G⁻¹ * G) := by rw [hGG, mul_one]
    _ = (F * G⁻¹) * G := by ring
    _ = G := by rw [h1, one_mul]

lemma cc_subst {B : ℚ⟦X⟧} (hB0 : constantCoeff B = 0) (f : ℚ⟦X⟧) :
    constantCoeff (f.subst B : ℚ⟦X⟧) = constantCoeff f := by
  have hBs : HasSubst B := HasSubst.of_constantCoeff_zero' hB0
  have hsplit : f = (f - C (constantCoeff f)) + C (constantCoeff f) := by ring
  conv_lhs => rw [hsplit]
  rw [subst_add hBs, map_add]
  have h0 : constantCoeff ((f - C (constantCoeff f)).subst B : ℚ⟦X⟧) = 0 :=
    constantCoeff_subst_eq_zero hB0 _ (by simp)
  rw [h0, subst_C, zero_add]
  exact PowerSeries.constantCoeff_C _

end A007549

open A007549 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007549.main := by
  intro A E1 E2 hA0 hE10 hE1 hE20 hE2 hAE n hn
  set B : ℚ⟦X⟧ := E1 - 1 with hB
  have hB0 : constantCoeff B = 0 := by simp [hB, hE10]
  have hBs : HasSubst B := HasSubst.of_constantCoeff_zero' hB0
  have hdB : d⁄dX ℚ B = d⁄dX ℚ E1 := by simp [hB]
  have h1X : ((1 + X : ℚ⟦X⟧).subst B : ℚ⟦X⟧) = E1 := by
    rw [← coe_substAlgHom hBs, map_add, map_one, substAlgHom_X hBs, hB]
    ring
  have hexp : (OMA.S_oeis_a007549.expSeries.subst B : ℚ⟦X⟧) = E2 := by
    refine ode_unique (h := d⁄dX ℚ E1) ?_ hE2 ?_ hE20
    · rw [derivative_subst hBs, A007549.deriv_exp, hdB, mul_comm]
    · rw [cc_subst hB0]
      simp [OMA.S_oeis_a007549.expSeries]
  have hstep : ∀ g : ℚ⟦X⟧, d⁄dX ℚ (g.subst B : ℚ⟦X⟧) =
      ((OMA.S_oeis_a007549.balaD g).subst B : ℚ⟦X⟧) := by
    intro g
    rw [derivative_subst hBs, hdB, hE1, hAE, ← hexp]
    simp only [OMA.S_oeis_a007549.balaD]
    rw [subst_mul hBs, subst_mul hBs, h1X]
    ring
  have hiter : ∀ (k : ℕ) (g : ℚ⟦X⟧), (d⁄dX ℚ)^[k] (g.subst B : ℚ⟦X⟧) =
      ((OMA.S_oeis_a007549.balaD^[k] g).subst B : ℚ⟦X⟧) := by
    intro k
    induction k with
    | zero => intro g; rfl
    | succ k ih =>
      intro g
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← constantCoeff_iterate_derivative, Function.iterate_succ_apply, hAE, ← hexp, hiter,
    cc_subst hB0]
  rfl
