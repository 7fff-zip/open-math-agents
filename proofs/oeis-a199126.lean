import OMAStatements.S_oeis_a199126

-- The three value counts sum to 3n (fiberwise card), so within one of each other iff all equal n.
open OMA.S_oeis_a199126 in
theorem OMA.solution : type_of% @OMA.S_oeis_a199126.main := fun n _ => by
  unfold a A190917 numOcc
  congr 1
  ext w
  have h := Finset.card_eq_sum_card_fiberwise (s := .univ) (f := w) fun _ _ => Finset.mem_univ _
  simp [Fin.sum_univ_three, Fin.forall_fin_succ] at h ⊢
  constructor <;> intro <;> simp_all
  omega
