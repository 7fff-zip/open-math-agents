import OMAStatements.S_mo_145622

/-!
# Proof of mo-145622: Updating the inverse of a real symmetric matrix pencil

We evaluate the polynomial matrix `P = X * A + B` at a scalar `s : ℝ` via
`Polynomial.evalRingHom s`. Since `Matrix.det` and `Matrix.adjugate` commute with
ring homomorphisms (`RingHom.map_det` and `RingHom.map_adjugate`), evaluating
`P.det` and `P.adjugate` at `s` yields `(s • A + B).det` and `(s • A + B).adjugate`.
Invertibility and the entrywise inverse formula then follow directly from
`Matrix.isUnit_iff_isUnit_det` and `Matrix.inv_def`.
-/

namespace OMA.P_mo_145622

open Matrix Polynomial

private lemma eval_pencil {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Matrix.map (fun i j => X * C (A i j) + C (B i j) : Matrix (Fin n) (Fin n) ℝ[X])
      (Polynomial.eval s) = s • A + B := by
  ext i j
  change Polynomial.eval s (X * C (A i j) + C (B i j)) = s * A i j + B i j
  simp
  exact mul_comm _ _

end OMA.P_mo_145622

open Matrix Polynomial OMA.P_mo_145622 in
theorem OMA.solution : type_of% @OMA.S_mo_145622.main := by
  intro n A B _ _ _ _ _ _ P s _
  have hmap : P.map (Polynomial.eval s) = s • A + B := eval_pencil A B s
  have hdet : P.det.eval s = (s • A + B).det := by
    simpa [hmap] using (RingHom.map_det (Polynomial.evalRingHom s) P)
  have hadj : ∀ i j, (P.adjugate i j).eval s = (s • A + B).adjugate i j := by
    intro i j
    have hij := congrArg (fun M => M i j) (RingHom.map_adjugate (Polynomial.evalRingHom s) P)
    simpa [hmap] using hij
  refine ⟨?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet]
  · intro _ i j
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      hdet, hadj i j, div_eq_inv_mul]
