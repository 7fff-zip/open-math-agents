import OMAStatements.S_mo_371060
import Mathlib

namespace H371

/-- The counterexample for `p = 7`: `a = (8, 2, 3, 4, 5, 6)`. -/
def a7 : ℕ → ℤ := fun k => if k = 1 then 8 else k

/-- `b = (1, 0, 0, 0, 0, 0)`, so that `a_i = i + 7 b_i`. -/
def b7 : ℕ → ℤ := fun k => if k = 1 then 1 else 0

lemma key : ∀ i j : Fin 6, ((j.val + 1 : ℕ) : ZMod 7) =
    ((((j.val + 1) * (i.val + 1) ^ 5) % 7 : ℕ) : ZMod 7) * ((i.val + 1 : ℕ) : ZMod 7) := by
  decide

lemma idx (i j : Fin 6) :
    (((j.val + 1 : ℕ) : ZMod 7) * ((i.val + 1 : ℕ) : ZMod 7)⁻¹) =
      ((((j.val + 1) * (i.val + 1) ^ 5) % 7 : ℕ) : ZMod 7) := by
  have h : ((i.val + 1 : ℕ) : ZMod 7) ≠ 0 := by
    revert i; decide
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact (mul_inv_eq_iff_eq_mul₀ h).mpr (key i j)

lemma entry (i j : Fin 6) : OMA.S_mo_371060.M 7 a7 i j =
    (a7 (((j.val + 1) * (i.val + 1) ^ 5) % 7) : ℚ) := by
  have h := idx i j
  simp only [OMA.S_mo_371060.M]
  rw [h, ZMod.val_natCast, Nat.mod_mod]

/-- The odd quadratic character mod 7 on 1, ..., 6: an eigenvector for the eigenvalue
`sum_k (k/7) a_k = 0`. -/
def v : Fin 6 → ℚ := ![1, 1, -1, 1, -1, -1]

lemma kernel : Matrix.mulVec (OMA.S_mo_371060.M 7 a7) v = 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, entry, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases i <;> simp [v, a7] <;> norm_num

lemma v_ne : v ≠ 0 := by
  intro hv
  have := congrFun hv 0
  simp [v] at this

end H371

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371060.main) := by
  intro h
  refine h 7 (by norm_num) (by norm_num) H371.a7 H371.b7 ?_ ?_ ?_
  · intro i h1 h2
    have h2' : i ≤ 6 := h2
    interval_cases i <;> simp [H371.a7, H371.b7]
  · refine ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    simp [H371.b7]
  · exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨H371.v, H371.v_ne, H371.kernel⟩
