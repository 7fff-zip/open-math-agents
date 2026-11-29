import OMAStatements.S_mo_443716
import Mathlib

open Matrix OMA.S_mo_443716

private theorem cost_zero {m n} (A : Matrix (Fin m) (Fin (n+1)) ℂ) (p : Params n) :
    cost A p = 0 ↔ A *ᵥ vector p = 0 ∧ ∀ i, ‖vector p i‖ = 1 := by
  unfold cost
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ Complex.normSq_nonneg _))
    (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun (i : Fin m) (_ : i ∈ Finset.univ) ↦ Complex.normSq_nonneg ((A *ᵥ vector p) i)),
    Finset.sum_eq_zero_iff_of_nonneg (fun (j : Fin n) (_ : j ∈ Finset.univ) ↦ sq_nonneg (p.1 j ^ 2 + p.2 j ^ 2 - 1)), Complex.normSq_eq_zero,
    Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero, funext_iff, Pi.zero_apply]
  constructor
  · rintro ⟨ha,hb⟩; refine ⟨ha, Fin.cases (by simp [vector]) (fun j ↦ ?_)⟩
    have hj := hb j
    have hh := Complex.norm_mul_self_eq_normSq (vector p (Fin.succ j))
    simp [vector, Complex.normSq_apply] at hh ⊢
    nlinarith [norm_nonneg (⟨p.1 j,p.2 j⟩ : ℂ)]
  · rintro ⟨ha,hb⟩; refine ⟨ha, fun j ↦ ?_⟩
    have hh := Complex.norm_mul_self_eq_normSq (vector p (Fin.succ j))
    rw [hb] at hh
    simpa [vector, Complex.normSq_apply, sq, eq_comm] using hh

theorem OMA.solution : type_of% @OMA.S_mo_443716.main := by
  constructor
  · intro m A; exact ⟨0, by simp, fun i ↦ Fin.elim0 i⟩
  intro m n A
  have hcont : Continuous (cost A) := by
    unfold cost Matrix.mulVec dotProduct
    apply Continuous.add
    · apply continuous_finsetSum; intro i _
      apply Complex.continuous_normSq.comp
      apply continuous_finsetSum; intro j _
      apply Continuous.mul continuous_const
      refine Fin.cases (by simp [vector]; fun_prop) (fun k ↦ ?_) j
      simp [vector]
      have he (p : Params n) : (⟨p.1 k,p.2 k⟩ : ℂ) = (p.1 k : ℂ) + (p.2 k : ℂ) * Complex.I := by apply Complex.ext <;> simp
      simp_rw [he]; fun_prop
    · fun_prop
  have hb : (box n).Nonempty := ⟨0, by simp [box, Set.mem_Icc]⟩
  obtain ⟨p,hp,hmin⟩ := isCompact_Icc.exists_isMinOn hb hcont.continuousOn
  refine ⟨⟨_, ⟨p,hp,rfl⟩, ?_⟩, ⟨?_,?_⟩, fun p _ ↦ (cost_zero A p).mp⟩
  · rintro _ ⟨q,hq,rfl⟩; exact hmin hq
  · rintro ⟨z,hz,hn⟩
    let w := (z 0)⁻¹ • z
    have hnz : z 0 ≠ 0 := by intro h; simpa [h] using hn 0
    have hw (i) : ‖w i‖ = 1 := by simp [w, hn]
    let q : Params n := (fun j ↦ (w j.succ).re, fun j ↦ (w j.succ).im)
    have hq : vector q = w := by
      ext i : 1; refine Fin.cases (by simp [vector,w,hnz]) (fun j ↦ ?_) i
      simp [vector,q]
    have hbox : q ∈ box n := by
      have hr (j : Fin n) := abs_le.mp ((Complex.abs_re_le_norm (w j.succ)).trans_eq (hw _))
      have hi (j : Fin n) := abs_le.mp ((Complex.abs_im_le_norm (w j.succ)).trans_eq (hw _))
      exact ⟨⟨fun j ↦ (hr j).1, fun j ↦ (hi j).1⟩, ⟨fun j ↦ (hr j).2, fun j ↦ (hi j).2⟩⟩
    refine ⟨⟨q,hbox,(cost_zero A q).mpr ?_⟩, ?_⟩
    · rw [hq]; exact ⟨by simp [w, Matrix.mulVec_smul, hz],hw⟩
    · rintro _ ⟨q,_,rfl⟩
      unfold cost; exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · rintro ⟨⟨q,_,hq⟩,_⟩; exact ⟨vector q, (cost_zero A q).mp hq⟩
