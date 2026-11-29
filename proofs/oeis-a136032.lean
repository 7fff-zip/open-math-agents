import OMAStatements.S_oeis_a136032

-- If A065341 n = 0 both counts are 0; otherwise it is a Mersenne composite (Nat.nth_mem_of_ne_zero),
-- hence squarefree, and for squarefree numbers the two factor counts agree.
open OMA.S_oeis_a136032 in
theorem OMA.solution : type_of% @OMA.S_oeis_a136032.main := fun hsq n _ => by
  unfold a A135975
  by_cases h : A065341 n = 0
  · simp [h]
  have hs := hsq _ (Nat.nth_mem_of_ne_zero h)
  exact ((ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hs.ne_zero).2 hs).symm
