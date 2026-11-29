import OMAStatements.S_oeis_a286013

-- Unfold everything so partTotal t k becomes k * t + (sum of range k) + k; then the unique
-- t is the quotient c from k | n - firstRow k, and omega with k * t as an atom does the rest.
open OMA.S_oeis_a286013 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a286013.main := by
  simp [largestParts, entry, partTotal, firstRow, sum_add_distrib]
  refine ⟨fun n k _ hk he => ?_, fun n _ => sum_congr rfl fun j _ => ?_⟩
  · split_ifs at he ⊢ with h
    have ⟨h1, c, hc⟩ := h
    exact ⟨c, ⟨by omega, by simp [hc, hk]; omega⟩, fun t ⟨e, _⟩ => Nat.mul_left_cancel hk (by omega)⟩
    omega
  split_ifs with h
  have ⟨h1, c, hc⟩ := h
  have := Nat.le_mul_of_pos_left c j.add_one_pos
  rw [sum_eq_single_of_mem c (by simp; omega) fun t _ ht => if_neg fun e => ht (Nat.mul_left_cancel j.add_one_pos (by omega)), if_pos (by omega), hc]
  simp; omega
  exact (sum_eq_zero fun t _ => if_neg fun e => h ⟨by omega, t, by omega⟩).symm
