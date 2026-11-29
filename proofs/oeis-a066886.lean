import OMAStatements.S_oeis_a066886

open OMA.S_oeis_a066886

private theorem sumIndices (n : ℕ) :
    2 * (∑ i : Fin n, i.val) + n = n ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith

private theorem transversal (p : ℕ) (σ : Equiv.Perm (Fin p)) :
    2 * (∑ i, entry p i (σ i)) = p * (p ^ 2 + 1) := by
  simp only [entry, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [Equiv.sum_comp σ (fun i : Fin p => i.val)]
  nlinarith [sumIndices p, congrArg (p * ·) (sumIndices p)]

theorem OMA.solution : type_of% @OMA.S_oeis_a066886.main := by
  intro p _ σ _
  have h := transversal p σ
  omega
