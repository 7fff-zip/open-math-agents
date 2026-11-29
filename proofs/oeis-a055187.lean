import OMAStatements.S_oeis_a055187

namespace OMA.P055187

open OMA.S_oeis_a055187

lemma iter_prefix (m j : ℕ) : step^[m] [1] <+: step^[m + j] [1] := by
  induction j with
  | zero => exact List.prefix_refl _
  | succ j ih =>
    refine ih.trans ?_
    rw [show m + (j + 1) = (m + j) + 1 by omega, Function.iterate_succ_apply']
    exact List.prefix_append _ _

lemma getD_of_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma len14 : (step^[14] [1]).length = 287 := by
  decide +kernel

lemma val14 : (step^[14] [1]).getD 239 0 = 35 := by
  decide +kernel

lemma a240 : a 240 = 35 := by
  have hp := iter_prefix 14 226
  have e : (step^[14] [1]).getD 239 0 = (step^[14 + 226] [1]).getD 239 0 :=
    getD_of_prefix hp (by rw [len14]; norm_num)
  show (step^[240] [1]).getD 239 0 = 35
  exact e.symm.trans val14

end OMA.P055187

open OMA.S_oeis_a055187 OMA.P055187 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a055187.main) := by
  rintro ⟨-, h, -⟩
  have h1 := (h 240 (by norm_num)).2
  rw [a240] at h1
  push_cast at h1
  have e : Real.sqrt ((16 : ℝ) ^ 2) = 16 := Real.sqrt_sq (by norm_num)
  have hs := Real.sqrt_le_sqrt (show (240 : ℝ) ≤ 16 ^ 2 by norm_num)
  linarith
