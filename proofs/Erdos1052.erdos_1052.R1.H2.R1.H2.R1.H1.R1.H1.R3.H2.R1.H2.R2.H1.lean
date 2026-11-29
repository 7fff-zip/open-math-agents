import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R2

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R2.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ S hS hlarge _ _ _ _ _ h19
  intro _ _ _ _ _ _ _ h137 _ hodd
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn.2
  have hp19 : Nat.Prime 19 := by decide
  have hf19 : n.factorization 19 = 1 := by
    have hpos : 1 ≤ n.factorization 19 := hp19.factorization_pos_of_dvd hn0 h19
    by_contra hne
    have htwo : 2 ≤ n.factorization 19 :=
      Nat.succ_le_of_lt (lt_of_le_of_ne hpos (fun h => hne h.symm))
    have hdvd : 19 ^ 2 ∣ n := (hp19.pow_dvd_iff_le_factorization hn0).2 htwo
    have hmem : 19 ∈ S := (hS 19).2 ⟨hp19, by decide, hdvd⟩
    exact (by decide : ¬ 128 ≤ 19) (hlarge 19 hmem).1
  have h137prime : Nat.Prime 137089 := ((hS 137089).1 h137).1
  have h137dvd : 137089 ∣ n :=
    (show (137089 : ℕ) ∣ 137089 ^ 2 by rw [pow_two]; exact dvd_mul_right _ _).trans
      ((hS 137089).1 h137).2.2
  have hsub : ({19, 137089} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hp19.mem_primeFactors h19 hn0
    · exact h137prime.mem_primeFactors h137dvd hn0
  have hfive19 : 5 ∣ 1 + 19 ^ n.factorization 19 := by rw [hf19]; norm_num
  have hfive137 : 5 ∣ 1 + 137089 ^ n.factorization 137089 := by
    have he : Odd (n.factorization 137089) := Nat.odd_iff.2 hodd
    apply (ZMod.natCast_eq_zero_iff _ 5).1
    push_cast
    rw [show (137089 : ZMod 5) = -1 by decide, he.neg_one_pow, add_neg_cancel]
  have hsubsetProduct := Finset.prod_dvd_prod_of_subset _ _
    (fun p : ℕ => 1 + p ^ n.factorization p) hsub
  have hpair : (1 + 19 ^ n.factorization 19) * (1 + 137089 ^ n.factorization 137089) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    simpa [Finset.prod_insert] using hsubsetProduct
  have h25 : 5 ^ 2 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, pow_two]
    exact (mul_dvd_mul hfive19 hfive137).trans hpair
  have h5mem : 5 ∈ S := (hS 5).2
    ⟨by decide, by decide, (show Nat.Coprime (5 ^ 2) 2 by decide).dvd_of_dvd_mul_left h25⟩
  exact ((by decide : ¬ 128 ≤ 5) (hlarge 5 h5mem).1).elim
