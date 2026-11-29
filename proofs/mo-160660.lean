import OMAStatements.S_mo_160660

open OMA.S_mo_160660

private theorem oneStep {n : ℕ} (H : History n) (p : Fin (n+1)) :
    profile (labels (n+1) (H,p)) = grow (profile (labels n H)) (labels n H p) := by
  classical
  let L := labels n H
  let rest : Profile := ∑ i ∈ Finset.univ.erase p, Finsupp.single (L i) 1
  have split : profile L = rest + Finsupp.single (L p) 1 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ p)).symm
  change _ = grow (profile L) (L p)
  rw [split]
  simp only [grow, add_tsub_cancel_right]
  unfold profile
  rw [Fin.sum_univ_castSucc]
  simp only [labels, Fin.lastCases_last, Fin.lastCases_castSucc]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
  simp only
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.ne_of_mem_erase hi, L]

private theorem countHist (n : ℕ) : Fintype.card (History n) = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (History n × Fin (n+1)) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, Nat.factorial_succ, Nat.mul_comm]

private theorem sumHist (n : ℕ) (F : Profile → ℚ) :
    (∑ H : History n, F (profile (labels n H))) = tally n F := by
  classical
  induction n generalizing F with
  | zero =>
    change (∑ _ : Unit, F (profile (fun _ : Fin 1 => (0,true)))) = _
    simp [profile, tally]
  | succ n ih =>
    change (∑ H : History n × Fin (n+1), F (profile (labels (n+1) H))) = _
    rw [Fintype.sum_prod_type, tally, ← ih]
    apply Finset.sum_congr rfl
    intro H _
    simp_rw [oneStep]
    let P := profile (labels n H)
    let f (v : Kind) (c : ℕ) : ℚ := c * F (grow P v)
    change _ = (∑ i, Finsupp.single (labels n H i) (1 : ℕ)).sum f
    rw [← Finsupp.sum_finsetSum_index (h := f) (by simp [f]) (by simp [f, add_mul])]
    simp [Finsupp.sum_single_index, f, P]

theorem OMA.solution : type_of% @OMA.S_mo_160660.main := by
  intro n F
  exact ⟨countHist n, congrArg (fun z : ℚ => z / n.factorial) (sumHist n F)⟩
