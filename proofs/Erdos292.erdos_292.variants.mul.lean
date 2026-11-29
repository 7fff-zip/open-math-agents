import FormalConjectures.ErdosProblems.«292»

/-! Replace `1 / m` in the representation for `m` by `m⁻¹` times the representation for `n`. -/

open Finset in
theorem OMA.solution : type_of% @Erdos292.erdos_292.variants.mul := by
  rintro m ⟨S, hS, hm, h⟩ n ⟨T, hT, hn, k⟩
  have mp := (mem_Icc.1 (hS hm)).1
  have le {b} (hb : b ∈ T) := Nat.le_mul_of_pos_right m (mem_Icc.1 (hT hb)).1
  refine ⟨S.erase m ∪ T.image (m * ·), union_subset ?_ ?_,
    by simp; exact .inr ⟨n, hn, .inl rfl⟩, ?_⟩
  · exact (erase_subset m S).trans (hS.trans (Icc_subset_Icc_right (le hn)))
  · exact image_subset_iff.2 fun b hb => mem_Icc.2
      ⟨mp.trans (le hb), Nat.mul_le_mul_left m (mem_Icc.1 (hT hb)).2⟩
  · rw [sum_union (disjoint_right.2 <| forall_mem_image.2 fun b hb ha =>
        (mem_erase.1 ha).1 ((mem_Icc.1 (hS (mem_erase.1 ha).2)).2.antisymm (le hb))),
      sum_erase_eq_sub hm, sum_image fun _ _ _ _ => mul_left_cancel₀ (by omega)]
    simp_all [one_div, ← sum_mul]
