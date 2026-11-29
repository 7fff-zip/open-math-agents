import OMAStatements.S_oeis_a247308

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.S_oeis_a247308.length_terms (n : ℕ) :
    (OMA.S_oeis_a247308.terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [OMA.S_oeis_a247308.terms, ih]

theorem OMA.S_oeis_a247308.getD_terms (n : ℕ) : ∀ j : ℕ, j < n →
    (OMA.S_oeis_a247308.terms n).getD j 0 = OMA.S_oeis_a247308.a (n - 1 - j) := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    have hT : OMA.S_oeis_a247308.terms (n + 1)
        = OMA.S_oeis_a247308.a n :: OMA.S_oeis_a247308.terms n := rfl
    rw [hT]
    cases j with
    | zero => simp
    | succ j =>
      rw [List.getD_cons_succ, ih j (by omega)]
      rw [show n + 1 - 1 - (j + 1) = n - 1 - j by omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a247308.main := by
  intro d
  have hlen : (OMA.S_oeis_a247308.terms (d + 17)).length = d + 17 :=
    OMA.S_oeis_a247308.length_terms _
  have hc : ¬ ((OMA.S_oeis_a247308.terms (d + 17)).length < 17) := by
    rw [hlen]; omega
  have g : ∀ j m : ℕ, j < d + 17 → d + 17 - 1 - j = m →
      (OMA.S_oeis_a247308.terms (d + 17)).getD j 0 = OMA.S_oeis_a247308.a m := by
    intro j m hj hm
    rw [← hm]
    exact OMA.S_oeis_a247308.getD_terms (d + 17) j hj
  show OMA.S_oeis_a247308.nextTerm (OMA.S_oeis_a247308.terms (d + 17)) = _
  rw [OMA.S_oeis_a247308.nextTerm, if_neg hc]
  rw [g 0 (d + 16) (by omega) (by omega), g 1 (d + 15) (by omega) (by omega),
    g 2 (d + 14) (by omega) (by omega), g 3 (d + 13) (by omega) (by omega),
    g 4 (d + 12) (by omega) (by omega), g 5 (d + 11) (by omega) (by omega),
    g 6 (d + 10) (by omega) (by omega), g 7 (d + 9) (by omega) (by omega),
    g 8 (d + 8) (by omega) (by omega), g 9 (d + 7) (by omega) (by omega),
    g 10 (d + 6) (by omega) (by omega), g 11 (d + 5) (by omega) (by omega),
    g 12 (d + 4) (by omega) (by omega), g 13 (d + 3) (by omega) (by omega),
    g 14 (d + 2) (by omega) (by omega), g 15 (d + 1) (by omega) (by omega),
    g 16 d (by omega) (by omega)]
