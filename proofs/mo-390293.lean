import OMAStatements.S_mo_390293
import Mathlib

namespace OMA.P390293

open OMA.S_mo_390293 Filter Topology Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def L1 (e : ℝ) : Mat := !![e, 0; 3 / 5, 4 / 5]
noncomputable def L0 (e : ℝ) : Mat := !![e, 0; 0, 1]
noncomputable def S : Mat := !![0, 3 / 5; 3 / 5, 0]
noncomputable def DL : Mat := !![0, 0; 3 / 5, -1 / 5]

theorem dL (e : ℝ) : L1 e - L0 e = DL := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [L1, L0, DL] <;> norm_num

theorem dA (e : ℝ) : L1 e * (L1 e).transpose - L0 e * (L0 e).transpose = e • S := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [L1, L0, S, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring

theorem entries1 (e : ℝ) (he0 : 0 < e) (he : e ≤ 1) (i j : Fin 2) :
    (L1 e * (L1 e).transpose) i j ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp [L1, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

theorem entries0 (e : ℝ) (he0 : 0 < e) (he : e ≤ 1) (i j : Fin 2) :
    (L0 e * (L0 e).transpose) i j ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp [L0, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

theorem posdef_of (L : Mat) (h : L.det ≠ 0) : (L * L.transpose).PosDef := by
  have hinj : Function.Injective L.vecMul :=
    vecMul_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr h))
  have := PosDef.mul_conjTranspose_self L hinj
  rwa [conjTranspose_eq_transpose_of_trivial] at this

theorem chol1 (e : ℝ) (he0 : 0 < e) : IsCholFactor (L1 e) (L1 e * (L1 e).transpose) := by
  refine ⟨?_, ?_, rfl⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp [L1] at hij ⊢
  · intro i; fin_cases i <;> simp [L1, he0]

theorem chol0 (e : ℝ) (he0 : 0 < e) : IsCholFactor (L0 e) (L0 e * (L0 e).transpose) := by
  refine ⟨?_, ?_, rfl⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp [L0] at hij ⊢
  · intro i; fin_cases i <;> simp [L0, he0]

theorem specNorm_pos (X : Mat) (hX : X ≠ 0) : 0 < specNorm X := by
  unfold specNorm
  refine norm_pos_iff.mpr ?_
  intro h
  exact hX ((EmbeddingLike.map_eq_zero_iff).mp h)

theorem specNorm_smul (e : ℝ) (X : Mat) : specNorm (e • X) = |e| * specNorm X := by
  simp [specNorm, norm_smul]

theorem DL_ne : DL ≠ 0 := by
  intro h
  have := congrFun (congrFun h 1) 0
  simp [DL] at this

theorem S_ne : S ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [S] at this

end OMA.P390293

/-- n = 2, C = 1: A = L1 L1^T and B = L0 L0^T with L1 = [[e,0],[3/5,4/5]], L0 = [[e,0],[0,1]]
(c = 3/5 versus c = 0); ‖A - B‖ = e ‖S‖ → 0 while L1 - L0 is a fixed nonzero matrix. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390293.main) := by
  open OMA.P390293 OMA.S_mo_390293 in
  intro h
  obtain ⟨ω, -, -, hω, hineq⟩ := h 2 1 one_pos
  have hD := specNorm_pos DL DL_ne
  have hK := specNorm_pos S S_ne
  obtain ⟨δ, hδ, hδω⟩ := Metric.tendsto_nhdsWithin_nhds.mp hω _ hD
  set e : ℝ := min (1 / 2) (δ / (2 * specNorm S)) with he_def
  have he0 : 0 < e := lt_min (by norm_num) (div_pos hδ (by positivity))
  have he1 : e ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have he2 : e * specNorm S < δ := by
    have : e ≤ δ / (2 * specNorm S) := min_le_right _ _
    calc e * specNorm S ≤ δ / (2 * specNorm S) * specNorm S := by gcongr
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  have det1 : (L1 e).det ≠ 0 := by
    rw [L1, Matrix.det_fin_two_of]; intro h0; nlinarith
  have det0 : (L0 e).det ≠ 0 := by
    rw [L0, Matrix.det_fin_two_of]; intro h0; nlinarith
  have key := hineq _ _ _ _ (posdef_of _ det1) (posdef_of _ det0) (entries1 e he0 he1)
    (entries0 e he0 he1) (chol1 e he0) (chol0 e he0)
  rw [dL, dA, specNorm_smul, abs_of_pos he0] at key
  have hpos : 0 < e * specNorm S := mul_pos he0 hK
  have := hδω (Set.mem_Ioi.mpr hpos) (by rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; exact he2)
  rw [Real.dist_eq, sub_zero] at this
  have := lt_of_le_of_lt (le_abs_self _) this
  linarith
