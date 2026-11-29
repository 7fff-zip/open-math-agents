import OMAStatements.S_mo_45330
import Mathlib

/-- The path `0 - 1 - 2 - 3`. -/
def OMA.P4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun i j => j.val = i.val + 1)

/-- Four unit vectors of `ℂ^3` whose orthogonality graph is the path. -/
noncomputable def OMA.vecs : Fin 4 → Fin 3 → ℂ :=
  ![![0, 3/5, 4/5], ![1, 0, 0], ![0, 1, 0], ![3/5, 0, 4/5]]

theorem OMA.vecs_rep : OMA.S_mo_45330.IsOrthRep OMA.P4 OMA.vecs := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> simp [OMA.S_mo_45330.ip, OMA.vecs, Fin.sum_univ_three, map_ofNat] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_45330.ip, OMA.vecs, OMA.P4, SimpleGraph.fromRel_adj, Fin.sum_univ_three] at hij ⊢

/-- A `3 × 3` unitary matrix with zero diagonal is supported on one of the two `3`-cycles. -/
theorem OMA.zero_diag_type (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (Fin 3) ℂ) (hd : ∀ k, M k k = 0) :
    (M 0 1 = 0 ∧ M 1 2 = 0 ∧ M 2 0 = 0) ∨ (M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 2 1 = 0) := by
  have h1 : M * star M = 1 := Matrix.mem_unitaryGroup_iff.mp hM
  have h2 : star M * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
  have d0 := hd 0
  have d1 := hd 1
  have d2 := hd 2
  have r00 := congrFun (congrFun h1 0) 0
  have r11 := congrFun (congrFun h1 1) 1
  have r22 := congrFun (congrFun h1 2) 2
  have r01 := congrFun (congrFun h1 0) 1
  have r02 := congrFun (congrFun h1 0) 2
  have r12 := congrFun (congrFun h1 1) 2
  have c12 := congrFun (congrFun h2 1) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, d0, d1, d2] at r00 r11 r22 r01 r02 r12 c12
  by_cases h : M 0 1 = 0
  · left
    have h02 : M 0 2 ≠ 0 := by
      intro h'
      simp [h, h'] at r00
    have h12 : M 1 2 = 0 := r01.resolve_left h02
    have h10 : M 1 0 ≠ 0 := by
      intro h'
      simp [h12, h'] at r11
    exact ⟨h, h12, r12.resolve_left h10⟩
  · right
    have h02 : M 0 2 = 0 := c12.resolve_left h
    have h21 : M 2 1 = 0 := r02.resolve_left h
    have h20 : M 2 0 ≠ 0 := by
      intro h'
      simp [h21, h'] at r22
    exact ⟨h02, r12.resolve_right h20, h21⟩

/-- Among three zero-diagonal `3 × 3` unitaries, one of `AB`, `BC`, `ABC` has zero diagonal. -/
theorem OMA.no_three (A B C : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin 3) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hC : C ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (dA : ∀ k, A k k = 0) (dB : ∀ k, B k k = 0) (dC : ∀ k, C k k = 0) :
    (∀ k, (A * B) k k = 0) ∨ (∀ k, (B * C) k k = 0) ∨ (∀ k, (A * B * C) k k = 0) := by
  have a00 := dA 0
  have a11 := dA 1
  have a22 := dA 2
  have b00 := dB 0
  have b11 := dB 1
  have b22 := dB 2
  have c00 := dC 0
  have c11 := dC 1
  have c22 := dC 2
  rcases OMA.zero_diag_type A hA dA with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
  rcases OMA.zero_diag_type B hB dB with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
  rcases OMA.zero_diag_type C hC dC with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  all_goals first
    | (left; intro k; fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_three, *]; done)
    | (right; left; intro k; fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_three, *]; done)
    | (right; right; intro k; fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_three, *])

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_45330.main) := by
  intro h
  obtain ⟨U, hU⟩ := h 4 3 OMA.P4 ⟨OMA.vecs, OMA.vecs_rep⟩
  have h01 := (hU 0 1 (by decide)).mpr (by simp [OMA.P4, SimpleGraph.fromRel_adj])
  have h12 := (hU 1 2 (by decide)).mpr (by simp [OMA.P4, SimpleGraph.fromRel_adj])
  have h23 := (hU 2 3 (by decide)).mpr (by simp [OMA.P4, SimpleGraph.fromRel_adj])
  have h02 := (hU 0 2 (by decide)).not.mpr (by simp [OMA.P4, SimpleGraph.fromRel_adj])
  have h13 := (hU 1 3 (by decide)).not.mpr (by simp [OMA.P4, SimpleGraph.fromRel_adj])
  have h03 := (hU 0 3 (by decide)).not.mpr (by simp [OMA.P4, SimpleGraph.fromRel_adj])
  have hA : star (U 0).1 * (U 1).1 ∈ Matrix.unitaryGroup (Fin 3) ℂ := ((U 0)⁻¹ * U 1).2
  have hB : star (U 1).1 * (U 2).1 ∈ Matrix.unitaryGroup (Fin 3) ℂ := ((U 1)⁻¹ * U 2).2
  have hC : star (U 2).1 * (U 3).1 ∈ Matrix.unitaryGroup (Fin 3) ℂ := ((U 2)⁻¹ * U 3).2
  have u1 : (U 1).1 * star (U 1).1 = 1 := Matrix.mem_unitaryGroup_iff.mp (U 1).2
  have u2 : (U 2).1 * star (U 2).1 = 1 := Matrix.mem_unitaryGroup_iff.mp (U 2).2
  have e1 : star (U 0).1 * (U 1).1 * (star (U 1).1 * (U 2).1) = star (U 0).1 * (U 2).1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U 1).1, u1, Matrix.one_mul]
  have e2 : star (U 1).1 * (U 2).1 * (star (U 2).1 * (U 3).1) = star (U 1).1 * (U 3).1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U 2).1, u2, Matrix.one_mul]
  have e3 : star (U 0).1 * (U 1).1 * (star (U 1).1 * (U 2).1) * (star (U 2).1 * (U 3).1)
      = star (U 0).1 * (U 3).1 := by
    rw [e1, Matrix.mul_assoc, ← Matrix.mul_assoc (U 2).1, u2, Matrix.one_mul]
  rcases OMA.no_three _ _ _ hA hB hC h01 h12 h23 with k1 | k2 | k3
  · rw [e1] at k1
    exact h02 k1
  · rw [e2] at k2
    exact h13 k2
  · rw [e3] at k3
    exact h03 k3
