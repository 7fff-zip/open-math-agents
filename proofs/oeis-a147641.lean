import OMAStatements.S_oeis_a147641

open OMA.S_oeis_a147641

theorem OMA.solution : type_of% @OMA.S_oeis_a147641.main := by
  intro habc
  have hsplit : admitted 162 12005 :=
    ⟨by decide, by decide, by decide, 3, by decide, by decide⟩
  have hrad : UniqueFactorizationMonoid.radical (162 * 12005 * (162 + 12005) : ℕ) = 4830 := by
    rw [Nat.radical_eq_prod_primeFactors,
      show (162 * 12005 * (162 + 12005) : ℕ) = 2 * 3^4 * 5 * 7^4 * 23^3 by decide]
    simp (disch := decide) only [Nat.primeFactors_mul, Nat.primeFactors_pow,
      (by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 3).primeFactors,
      (by decide : Nat.Prime 5).primeFactors, (by decide : Nat.Prime 7).primeFactors,
      (by decide : Nat.Prime 23).primeFactors]
    decide
  have hmerit : 1 < merit 162 12005 := by
    unfold merit
    rw [hrad]
    norm_num only [Nat.reduceAdd, Nat.cast_ofNat]
    apply (lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 4830))).2
    simpa using Real.log_lt_log (by norm_num : (0 : ℝ) < 4830) (by norm_num : (4830 : ℝ) < 12167)
  let ε := merit 162 12005 - 1
  have hexc := (habc ε (sub_pos.mpr hmerit)).image Prod.snd
  apply ((Set.finite_Iic (12167 : ℕ)).union hexc).subset
  rintro b ⟨a, hrec⟩
  by_cases hsmall : a + b ≤ 12167
  · exact Or.inl (show b ≤ 12167 by omega)
  · obtain ⟨ha, _, hearlier⟩ := hrec
    have ht := hearlier 162 12005 hsplit (by omega)
    refine Or.inr ⟨(a, b), ⟨ha.1, by have := ha.2.1; omega, ha.2.2.1, ?_⟩, rfl⟩
    change 1 + (merit 162 12005 - 1) < merit a b
    linarith
