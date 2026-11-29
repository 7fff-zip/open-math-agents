import Mathlib

namespace OMA.S_mo_308840

def normPower {n : ℕ} (p : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, |x i| ^ p

noncomputable def normPolynomial {n r : ℕ} (p : ℕ)
    (L : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : MvPolynomial (Fin r) ℝ :=
  ∑ i : Fin n, ((LinearMap.toMatrix' L).toMvPolynomial i) ^ p

/-- Two subspaces of real ell-p space, with p a positive even integer,
are linearly isometric exactly when a change of basis identifies their
homogeneous degree-p norm polynomials. Polynomial equality amounts to
finitely many coefficient equations in the change-of-basis entries.
Source: https://mathoverflow.net/questions/308840 -/
theorem main :
    ∀ (n r s p : ℕ) (X Y : Submodule ℝ (Fin n → ℝ))
      (bX : Module.Basis (Fin r) ℝ X) (bY : Module.Basis (Fin s) ℝ Y),
      0 < p → Even p →
      ((∃ U : X ≃ₗ[ℝ] Y, ∀ x : X, normPower p x.val = normPower p (U x).val) ↔
      (∃ S : (Fin r → ℝ) ≃ₗ[ℝ] (Fin s → ℝ),
        normPolynomial p (X.subtype.comp bX.equivFun.symm.toLinearMap) =
          normPolynomial p
            ((Y.subtype.comp bY.equivFun.symm.toLinearMap).comp S.toLinearMap))) := by
  sorry

end OMA.S_mo_308840
