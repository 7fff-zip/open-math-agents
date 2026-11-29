import OMAStatements.S_mo_453436
import Mathlib

/-!
Counterexample: `k = ℚ`, `F = ℚ[ℤ/2 × ℤ/2]`, `G = ℚ[ℤ/2]`, `φ` induced by the first projection,
`H = ⊥ = ℚ·1`. Then `x = (1,0) - (1,1) ∈ φ⁻¹(H)` since `φ x = 0`, but
`Δ x = (1,0) ⊗ (1,0) - (1,1) ⊗ (1,1)` is not in the image of `φ⁻¹(H) ⊗ φ⁻¹(H)`: the functional
`L(a ⊗ b) = ψ(a) χ(b)`, with `ψ(a)` the coefficient of `1` in `φ(a)` (zero on `φ⁻¹(H)`) and `χ(b)`
the coefficient of `(1,0)` in `b`, kills that image but takes the value `1·1 - 1·0 = 1` on `Δ x`.
-/

namespace OMA.MO453436Proof

open OMA.S_mo_453436 TensorProduct

abbrev F := AddMonoidAlgebra ℚ (ZMod 2 × ZMod 2)
abbrev G := AddMonoidAlgebra ℚ (ZMod 2)

noncomputable abbrev phi : F →ₐc[ℚ] G :=
  AddMonoidAlgebra.mapDomainBialgHom ℚ (AddMonoidHom.fst (ZMod 2) (ZMod 2))

theorem phi_single (g : ZMod 2 × ZMod 2) (r : ℚ) :
    phi (AddMonoidAlgebra.single g r) = AddMonoidAlgebra.single g.1 r := by
  simp only [phi, AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidHom.coe_fst]

theorem anti (x : F) : phi (HopfAlgebra.antipode ℚ x) = HopfAlgebra.antipode ℚ (phi x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single m r =>
    rw [AddMonoidAlgebra.antipode_single, phi_single, phi_single, AddMonoidAlgebra.antipode_single]
    rfl

theorem bot_hopf : IsHopfSubalgebra (⊥ : Subalgebra ℚ G) := by
  constructor
  · intro x hx
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp hx
    rw [Bialgebra.comul_algebraMap, Algebra.TensorProduct.algebraMap_apply]
    refine LinearMap.mem_range.mpr
      ⟨(⟨algebraMap ℚ G r, Subalgebra.algebraMap_mem _ r⟩ : (⊥ : Subalgebra ℚ G)) ⊗ₜ
        (1 : (⊥ : Subalgebra ℚ G)), ?_⟩
    rw [TensorProduct.map_tmul]
    rfl
  · intro x hx
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp hx
    rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) r

/-- Coefficient functional on `G`. -/
noncomputable def evG (g : ZMod 2) : G →ₗ[ℚ] ℚ where
  toFun x := x.coeff g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coefficient functional on `F`. -/
noncomputable def evF (g : ZMod 2 × ZMod 2) : F →ₗ[ℚ] ℚ where
  toFun x := x.coeff g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `ψ(a)`: the coefficient of `1` in `φ(a)`. -/
noncomputable def psi : F →ₗ[ℚ] ℚ := (evG 1) ∘ₗ phi.toLinearMap

/-- The separating functional on `F ⊗ F`. -/
noncomputable def L : F ⊗[ℚ] F →ₗ[ℚ] ℚ := TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ psi (evF (1, 0)))

theorem L_tmul (a b : F) : L (a ⊗ₜ b) = psi a * evF (1, 0) b := by
  rw [L, TensorProduct.lift.tmul]
  rfl

theorem psi_single (g : ZMod 2 × ZMod 2) : psi (AddMonoidAlgebra.single g 1) =
    Finsupp.single g.1 (1 : ℚ) 1 := by
  show evG 1 (phi (AddMonoidAlgebra.single g 1)) = _
  rw [phi_single]
  rfl

theorem not_hopf : ¬ IsHopfSubalgebra ((⊥ : Subalgebra ℚ G).comap (phi : F →ₐ[ℚ] G)) := by
  rintro ⟨h1, -⟩
  have hpsi : ∀ a : F, a ∈ (⊥ : Subalgebra ℚ G).comap (phi : F →ₐ[ℚ] G) → psi a = 0 := by
    intro a ha
    rw [Subalgebra.mem_comap] at ha
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp ha
    have e : phi a = algebraMap ℚ G r := hr.symm
    show evG 1 (phi a) = 0
    rw [e]
    show Finsupp.single (0 : ZMod 2) (algebraMap ℚ ℚ r) 1 = 0
    rw [Finsupp.single_apply, if_neg (by decide)]
  set x : F := AddMonoidAlgebra.single (1, 0) 1 - AddMonoidAlgebra.single (1, 1) 1 with hxdef
  have hx : x ∈ (⊥ : Subalgebra ℚ G).comap (phi : F →ₐ[ℚ] G) := by
    rw [Subalgebra.mem_comap]
    have e : phi x = 0 := by
      rw [hxdef, map_sub, phi_single, phi_single]
      exact sub_self _
    show phi x ∈ (⊥ : Subalgebra ℚ G)
    rw [e]
    exact Subalgebra.zero_mem _
  have hL0 : ∀ t, L (TensorProduct.map
      ((⊥ : Subalgebra ℚ G).comap (phi : F →ₐ[ℚ] G)).val.toLinearMap
      ((⊥ : Subalgebra ℚ G).comap (phi : F →ₐ[ℚ] G)).val.toLinearMap t) = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      rw [TensorProduct.map_tmul, L_tmul]
      have : psi (a : F) = 0 := hpsi a a.2
      simp only [AlgHom.toLinearMap_apply, Subalgebra.coe_val]
      rw [this, zero_mul]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  have hcs : ∀ g : ZMod 2 × ZMod 2, Coalgebra.comul (R := ℚ) (AddMonoidAlgebra.single g (1 : ℚ)) =
      AddMonoidAlgebra.single g 1 ⊗ₜ AddMonoidAlgebra.single g 1 := by
    intro g
    rw [AddMonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul]
    rfl
  have hL1 : L (Coalgebra.comul (R := ℚ) x) = 1 := by
    rw [hxdef, map_sub, map_sub, hcs, hcs, L_tmul, L_tmul, psi_single, psi_single]
    show Finsupp.single (1 : ZMod 2) (1 : ℚ) 1 * Finsupp.single ((1, 0) : ZMod 2 × ZMod 2) (1 : ℚ) (1, 0) -
      Finsupp.single (1 : ZMod 2) (1 : ℚ) 1 * Finsupp.single ((1, 1) : ZMod 2 × ZMod 2) (1 : ℚ) (1, 0) = 1
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same, Finsupp.single_apply, if_neg (by decide)]
    norm_num
  obtain ⟨t, ht⟩ := LinearMap.mem_range.mp (h1 x hx)
  rw [← ht, hL0] at hL1
  exact zero_ne_one hL1

end OMA.MO453436Proof

open OMA.MO453436Proof in
theorem OMA.solution : type_of% @OMA.S_mo_453436.main := by
  intro h
  exact not_hopf (h ℚ F G phi anti ⊥ bot_hopf)
