import OMAStatements.S_mo_90740
import Mathlib

namespace OMA.P_mo_90740

open Matrix OMA.S_mo_90740

/-- The counterexample of the answer for `n = m = 3`: entries `1/2` in the first row. -/
noncomputable def B0 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun j _ => if j = 0 then 1 / 2 else 0

lemma A_eq : B0 * B0ᴴ = Matrix.of fun i j => if i = 0 ∧ j = 0 then (3 / 4 : ℂ) else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B0, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply] <;> norm_num

lemma lam_le : lambdaMax (B0 * B0ᴴ) ≤ 3 / 4 := by
  rw [A_eq]
  apply Real.sSup_le _ (by norm_num)
  rintro μ ⟨v, hv, h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  by_cases hv0 : v 0 = 0
  · have : v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hv
      funext i
      fin_cases i
      · exact hv0
      · exact hc.1
      · exact hc.2
    rcases this with h' | h'
    · rcases h1 with h1 | h1
      · have : μ = 0 := by exact_mod_cast h1
        linarith
      · exact absurd h1 h'
    · rcases h2 with h2 | h2
      · have : μ = 0 := by exact_mod_cast h2
        linarith
      · exact absurd h2 h'
  · have : (3 / 4 : ℂ) = μ := h0.resolve_right hv0
    have : (μ : ℂ) = ((3 / 4 : ℝ) : ℂ) := by rw [← this]; push_cast; ring
    have := Complex.ofReal_injective this
    linarith

/-- The same matrix with real entries. -/
noncomputable def R0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun j _ => if j = 0 then 1 / 2 else 0

lemma R0_map : R0.map (fun x : ℝ => (x : ℂ)) = B0 := by
  ext i j
  fin_cases i <;> simp [R0, B0]

lemma not_bound1 : ¬ Bound1 := by
  intro h
  have key := h 3 3 (by norm_num) (by norm_num) R0
  rw [R0_map] at key
  have hsup : (3 / 2 : ℝ) ≤ ⨆ j : Fin 3, ∑ k : Fin 3, R0 j k := by
    refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove 0)
    simp [R0, Fin.sum_univ_three]
    norm_num
  have hinf : (⨅ k : Fin 3, ∑ j : Fin 3, R0 j k) = 1 / 2 := by
    have : (fun k : Fin 3 => ∑ j : Fin 3, R0 j k) = fun _ => (1 / 2 : ℝ) := by
      funext k
      simp [R0, Fin.sum_univ_three]
    rw [this, ciInf_const]
  linarith [lam_le]

lemma not_bound2 : ¬ Bound2 := by
  intro h
  have key := h 3 3 (by norm_num) (by norm_num) B0
  have hsup : (3 / 2 : ℝ) ≤ ⨆ j : Fin 3, ∑ k : Fin 3, ‖B0 j k‖ := by
    refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove 0)
    simp [B0, Fin.sum_univ_three]
    norm_num
  have hinf : (⨅ k : Fin 3, ∑ j : Fin 3, ‖B0 j k‖) = 1 / 2 := by
    have : (fun k : Fin 3 => ∑ j : Fin 3, ‖B0 j k‖) = fun _ => (1 / 2 : ℝ) := by
      funext k
      simp [B0, Fin.sum_univ_three]
    rw [this, ciInf_const]
  linarith [lam_le]

end OMA.P_mo_90740

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90740.main) := by
  rintro (h | h)
  · exact OMA.P_mo_90740.not_bound1 h
  · exact OMA.P_mo_90740.not_bound2 h
