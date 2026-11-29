import OMAStatements.S_oeis_a138808

-- Split the card over the product (card_filter, sum_product); for each x the admissible y satisfy
-- y * x <= (n / p) * p = n, so they lie in Icc 1 (n / x).
open Finset OMA.S_oeis_a138808 in
theorem OMA.solution : type_of% @OMA.S_oeis_a138808.main := fun n _ => by
  rw [a, card_filter, sum_product]
  refine sum_le_sum fun x hx => ?_
  rw [← card_filter]
  refine (card_le_card (t := Icc 1 (n / x)) fun y hy => ?_).trans (by simp)
  simp only [mem_filter, mem_Icc] at hy hx ⊢
  obtain ⟨⟨h1, -⟩, p, hp, h2, h3⟩ := hy
  exact ⟨h1, (Nat.le_div_iff_mul_le (by omega)).2 ((Nat.mul_le_mul h3 h2).trans (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hp)).le)⟩
