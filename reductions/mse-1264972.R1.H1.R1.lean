import OMAReductions.R_mse_1264972_R1

/-!
# Nesterenko's corollary for positive integer radicands

The two inputs are the value theorem for the Ramanujan series at the
imaginary quadratic nome and the algebraicity relations from complex
multiplication. See Theorem 1 and the proofs of Corollaries 3, 4 and 6 in
Nesterenko, Modular functions and transcendence questions, 1996.
-/

namespace OMA.R_mse_1264972_R1_H1_R1

open IntermediateField
open scoped Cardinal

/-- Nesterenko's value theorem at the nomes of the lattices with parameter
`i * sqrt m`. The three entries following the nome are `E₂`, `E₄`, and `E₆`. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m →
    let e := Complex.ofReal (Real.exp (Real.pi * Real.sqrt m))
    let q := e⁻¹ ^ 2
    let v : Fin 4 → ℂ := ![q,
      1 - 24 * ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) * q^(n + 1),
      1 + 240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1) : ℂ) * q^(n + 1),
      1 - 504 * ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 1) : ℂ) * q^(n + 1)]
    ∃ j : Fin 3 ↪ Fin 4, AlgebraicIndependent ℚ (v ∘ j)

/-- For a lattice with complex multiplication, the three Eisenstein values
are algebraic after adjoining one normalized period to the base field. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m →
    let e := Complex.ofReal (Real.exp (Real.pi * Real.sqrt m))
    let q := e⁻¹ ^ 2
    let F := adjoin ℚ (Set.range (![Complex.ofReal Real.pi, e] : Fin 2 → ℂ))
    ∃ u : ℂ,
      IsAlgebraic (adjoin F {u})
        (1 - 24 * ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) * q^(n + 1)) ∧
      IsAlgebraic (adjoin F {u})
        (1 + 240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1) : ℂ) * q^(n + 1)) ∧
      IsAlgebraic (adjoin F {u})
        (1 - 504 * ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 1) : ℂ) * q^(n + 1))

lemma trdeg_simple_le_one (F : IntermediateField ℚ ℂ) (u : ℂ) :
    Algebra.trdeg F (adjoin F {u}) ≤ 1 := by
  let E := adjoin F ({u} : Set ℂ)
  let uE : E := ⟨u, subset_adjoin F _ (Set.mem_singleton u)⟩
  have hTop : adjoin F ({uE} : Set E) = ⊤ := by
    apply lift_injective E
    rw [lift_adjoin_simple, lift_top]
  have hAlg : Algebra.IsAlgebraic (adjoin F ({uE} : Set E)) E := by
    rw [hTop]
    infer_instance
  have : Algebra.IsAlgebraic (Algebra.adjoin F ({uE} : Set E)) E :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp hAlg
  simpa only [Cardinal.mk_singleton] using
    Algebra.IsAlgebraic.trdeg_le_cardinalMk F ({uE} : Set E)

set_option maxHeartbeats 3000000 in
lemma independent_generators_of_trdeg {K L ι : Type} [Field K] [Field L]
    [Algebra K L] [Finite ι] (v : ι → L)
    (hDegree : Cardinal.mk ι ≤ Algebra.trdeg K (adjoin K (Set.range v))) :
    AlgebraicIndependent K v := by
  let F := adjoin K (Set.range v)
  let w : ι → F := fun i ↦ ⟨v i, subset_adjoin K _ (Set.mem_range_self i)⟩
  have hTop : adjoin K (Set.range w) = ⊤ := by
    apply lift_injective F
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  have hAlg : Algebra.IsAlgebraic (adjoin K (Set.range w)) F := by
    rw [hTop]
    infer_instance
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range w)) F :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp hAlg
  have hBasis : IsTranscendenceBasis K w :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K w hDegree
  change AlgebraicIndependent K (F.val ∘ w)
  exact hBasis.1.map' (f := F.val) F.val.injective

theorem main : H1 → H2 → OMA.R_mse_1264972_R1.H1 := by
  intro hValues hCM m hm
  let e := Complex.ofReal (Real.exp (Real.pi * Real.sqrt m))
  let q := e⁻¹ ^ 2
  let p : ℂ := 1 - 24 * ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) * q^(n + 1)
  let r : ℂ := 1 + 240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1) : ℂ) * q^(n + 1)
  let s : ℂ := 1 - 504 * ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 1) : ℂ) * q^(n + 1)
  let v : Fin 4 → ℂ := ![q, p, r, s]
  let generators : Fin 2 → ℂ := ![Complex.ofReal Real.pi, e]
  let F := adjoin ℚ (Set.range generators)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3 ↪ Fin 4, AlgebraicIndependent ℚ (v ∘ j) := hValues m hm
  obtain ⟨u, hp, hr, hs⟩ :
      ∃ u : ℂ, IsAlgebraic (adjoin F {u}) p ∧ IsAlgebraic (adjoin F {u}) r ∧
        IsAlgebraic (adjoin F {u}) s := hCM m hm
  let E := adjoin F ({u} : Set ℂ)
  let A := algebraicClosure E ℂ
  have heF : e ∈ F := subset_adjoin ℚ _ ⟨1, rfl⟩
  have heE : e ∈ E := by
    exact E.algebraMap_mem ⟨e, heF⟩
  have hqE : q ∈ E := E.pow_mem (E.inv_mem heE) 2
  have hqA : q ∈ A := by
    exact A.algebraMap_mem ⟨q, hqE⟩
  have hvA (i : Fin 4) : v i ∈ A := by
    fin_cases i
    · exact hqA
    · exact mem_algebraicClosure_iff.mpr hp
    · exact mem_algebraicClosure_iff.mpr hr
    · exact mem_algebraicClosure_iff.mpr hs
  let w : Fin 3 → A := fun i ↦ ⟨v (j i), hvA (j i)⟩
  have hw : AlgebraicIndependent ℚ w :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ A ℂ) hj
  have hThree : 3 ≤ Algebra.trdeg ℚ A := by
    simpa only [Cardinal.mk_fin, Nat.cast_ofNat] using hw.cardinalMk_le_trdeg
  have : FaithfulSMul E A :=
    (faithfulSMul_iff_algebraMap_injective E A).mpr (algebraMap E A).injective
  have : FaithfulSMul F E :=
    (faithfulSMul_iff_algebraMap_injective F E).mpr (algebraMap F E).injective
  have hZero : Algebra.trdeg E A = 0 := trdeg_eq_zero
  have hA : Algebra.trdeg ℚ A = Algebra.trdeg ℚ E := by
    rw [← trdeg_add_eq ℚ E (A := A), hZero, add_zero]
  have hTwo : 2 ≤ Algebra.trdeg ℚ F := by
    by_contra hSmall
    have hOne : Algebra.trdeg ℚ F ≤ 1 :=
      le_of_not_gt (fun hLarge ↦ hSmall (Cardinal.two_le_iff_one_lt.mpr hLarge))
    have hBound : Algebra.trdeg ℚ A ≤ 2 := by
      rw [hA, ← trdeg_add_eq ℚ F (A := E)]
      exact (add_le_add hOne (trdeg_simple_le_one F u)).trans (by norm_num)
    exact (by norm_num : ¬ (3 : Cardinal) ≤ 2) (hThree.trans hBound)
  apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  have hMap : (IsScalarTower.toAlgHom ℚ ℝ ℂ) ∘
      (![Real.pi, Real.exp (Real.pi * Real.sqrt m)] : Fin 2 → ℝ) = generators := by
    funext i
    fin_cases i <;> rfl
  rw [hMap]
  exact independent_generators_of_trdeg generators (by simpa only [Cardinal.mk_fin, Nat.cast_ofNat])

end OMA.R_mse_1264972_R1_H1_R1
