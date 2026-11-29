import OMAStatements.S_mo_30610
import Mathlib

namespace OMA.P_mo_30610

open Matrix

abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev M4 := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ

/-- Block embedding: `A` acts on the plane of the coordinates `inl 0, inr 0`, `B` on the plane
of `inl 1, inr 1`. -/
def phi (p : M2 × M2) : M4 :=
  fromBlocks (diagonal ![p.1 0 0, p.2 0 0]) (diagonal ![p.1 0 1, p.2 0 1])
    (diagonal ![p.1 1 0, p.2 1 0]) (diagonal ![p.1 1 1, p.2 1 1])

/-- Left inverse of `phi`. -/
def psi (X : M4) : M2 × M2 :=
  (Matrix.of ![![X (Sum.inl 0) (Sum.inl 0), X (Sum.inl 0) (Sum.inr 0)],
      ![X (Sum.inr 0) (Sum.inl 0), X (Sum.inr 0) (Sum.inr 0)]],
    Matrix.of ![![X (Sum.inl 1) (Sum.inl 1), X (Sum.inl 1) (Sum.inr 1)],
      ![X (Sum.inr 1) (Sum.inl 1), X (Sum.inr 1) (Sum.inr 1)]])

lemma psi_phi (p : M2 × M2) : psi (phi p) = p := by
  obtain ⟨A, B⟩ := p
  simp only [psi, phi, Prod.mk.injEq]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

lemma phi_mul (p q : M2 × M2) : phi (p * q) = phi p * phi q := by
  obtain ⟨A, B⟩ := p
  obtain ⟨C, D⟩ := q
  ext s t
  rcases s with s | s <;> rcases t with t | t <;> fin_cases s <;> fin_cases t <;>
    simp [phi, Matrix.mul_apply, Fin.sum_univ_two, fromBlocks, diagonal]

lemma phi_one : phi 1 = 1 := by
  ext s t
  rcases s with s | s <;> rcases t with t | t <;> fin_cases s <;> fin_cases t <;>
    simp [phi, fromBlocks, diagonal]

lemma phi_mem (A B : M2) (hA : A.det = 1) (hB : B.det = 1) :
    phi (A, B) ∈ symplecticGroup (Fin 2) ℝ := by
  rw [SymplecticGroup.mem_iff]
  rw [det_fin_two] at hA hB
  ext s t
  rcases s with s | s <;> rcases t with t | t <;> fin_cases s <;> fin_cases t <;>
    simp [phi, J, Matrix.mul_apply, fromBlocks, diagonal] <;> linarith

lemma continuous_phi : Continuous phi := by
  unfold phi
  fun_prop

lemma isClosedEmbedding_phi : Topology.IsClosedEmbedding phi :=
  Function.LeftInverse.isClosedEmbedding psi_phi (by unfold psi; fun_prop) continuous_phi

/-- The embedding of `SL_2 × SL_2` into `Sp_4`. -/
def emb : SpecialLinearGroup (Fin 2) ℝ × SpecialLinearGroup (Fin 2) ℝ →*
    symplecticGroup (Fin 2) ℝ where
  toFun p := ⟨phi (p.1.1, p.2.1), phi_mem _ _ p.1.2 p.2.2⟩
  map_one' := Subtype.ext (by exact phi_one)
  map_mul' p q := Subtype.ext (by
    simpa [SpecialLinearGroup.coe_mul] using phi_mul (p.1.1, p.2.1) (q.1.1, q.2.1))

lemma emb_closed : Topology.IsClosedEmbedding
    (fun p => ((emb p : symplecticGroup (Fin 2) ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) :=
  isClosedEmbedding_phi.comp
    (SpecialLinearGroup.isClosedEmbedding_val.prodMap SpecialLinearGroup.isClosedEmbedding_val)

end OMA.P_mo_30610

theorem OMA.solution : type_of% @OMA.S_mo_30610.main :=
  ⟨OMA.P_mo_30610.emb, fun _ _ h => OMA.P_mo_30610.emb_closed.injective (congrArg Subtype.val h),
    OMA.P_mo_30610.emb_closed⟩
