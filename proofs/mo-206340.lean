import OMAStatements.S_mo_206340
import Mathlib

open OMA.S_mo_206340

namespace Proof_mo_206340

theorem main : ∀ (K : Type*) [Field K] (d : ℕ) (S T : Finset K),
    Module.finrank K (LinearMap.ker (conditions K d S T)) =
      d + 1 - (rows K d S T).rank ∧
    d + 1 - (S.card + T.card) ≤ Module.finrank K (LinearMap.ker (conditions K d S T)) := by
  intro K _ d S T
  classical
  let b := Polynomial.degreeLT.basis K (d+1)
  let e := Pi.basisFun K (↥S ⊕ ↥T)
  let L := conditions K d S T
  have mat : LinearMap.toMatrix b e L = rows K d S T := by
    ext i j
    cases i with
    | inl s => simp [LinearMap.toMatrix_apply, b, e, L, conditions, rows, Polynomial.leval]
    | inr t => simp [LinearMap.toMatrix_apply, b, e, L, conditions, rows, Polynomial.leval,
                      Polynomial.derivative_X_pow]
  have rk : (rows K d S T).rank = Module.finrank K (LinearMap.range L) := by
    rw [← mat, Matrix.rank_eq_finrank_range_toLin _ e b, Matrix.toLin_toMatrix]
  have dim := L.finrank_range_add_finrank_ker
  have hd : Module.finrank K (Polynomial.degreeLT K (d+1)) = d+1 := by
    simpa using Module.finrank_eq_card_basis b
  rw [hd] at dim
  have bound := (LinearMap.range L).finrank_le
  simp at bound
  change Module.finrank K (LinearMap.ker L) = _ ∧ _ ≤ Module.finrank K (LinearMap.ker L)
  omega

end Proof_mo_206340

theorem OMA.solution : type_of% @OMA.S_mo_206340.main := Proof_mo_206340.main
