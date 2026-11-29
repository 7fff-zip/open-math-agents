import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1

open CollatzConjecture

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1.H2 := by
  classical
  intro a b s hs ⟨d, k₀, hd, h⟩
  refine ⟨2 * d, 2 ^ k₀, by omega, ?_⟩
  intro X hX
  let k := Nat.log 2 X
  have lo : 2 ^ k ≤ X := Nat.pow_log_le_self 2 (by
    have := pow_pos (by decide : 0 < 2) k₀
    omega)
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  change X < 2 ^ (k + 1) at hi
  rw [pow_succ'] at hi
  have cover := h k (Nat.le_log_of_pow_le (by decide) hX)
  refine le_trans (by change X ≤ 2 * 2 ^ k; omega) ?_
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  refine cover.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro n hn
  obtain ⟨hmem, t, ht⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.range_mono lo hmem,
    s + t, by rw [Function.iterate_add_apply, ht, hs]⟩
