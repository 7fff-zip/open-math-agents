import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2.H2 := by
  intro n hn hnsq ha1 S hS hsimp hsum2 hge1
  set a := padicValNat 2 n
  have hn0 : n ≠ 0 := hn.2.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2pow : 2 ^ a ∣ n := pow_padicValNat_dvd
  have hSne : S.Nonempty := by
    by_contra hnot
    refine hnsq (Nat.squarefree_iff_prime_squarefree.mpr fun p hp hsq => ?_)
    have hp2 : p ≠ 2 := by
      rintro rfl
      have hpow1 : 2 ^ (a + 1) ∣ n := by
        rw [pow_succ, ← Nat.mul_div_cancel' h2pow]
        exact Nat.mul_dvd_mul_left _ ((dvd_mul_right 2 2).trans hsq)
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp hpow1
      rw [Nat.factorization_def n Nat.prime_two] at hle; omega
    have hsq' : p ^ 2 ∣ n / 2 ^ a := by simpa [sq] using hsq
    exact hnot ⟨p, (hS p).mpr ⟨hp, hp2, hsq'.trans (Nat.div_dvd_of_dvd h2pow)⟩⟩
  have hsubP : (2 ^ a + 1).primeFactors ⊆
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := fun q hq => by
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      have := (Nat.dvd_add_right (dvd_pow_self 2 (by omega : a ≠ 0))).mp hqd; omega
    have hqf1 := hsimp q hqpr hqd
    refine Finset.mem_filter.mpr ⟨?_, hq2, hqf1⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hdisj : Disjoint (2 ^ a + 1).primeFactors S := Finset.disjoint_left.mpr fun q hq1 hqS => by
    have hqf1 := (Finset.mem_filter.mp (hsubP hq1)).2.2
    obtain ⟨hqpr, _, hsq⟩ := (hS q).mp hqS
    have := (hqpr.pow_dvd_iff_le_factorization hn0).mp hsq; omega
  have hsubU : (2 ^ a + 1).primeFactors ∪ S ⊆ n.primeFactors.erase 2 := fun q hq => by
    rcases Finset.mem_union.mp hq with hq1 | hqS
    · obtain ⟨hqpf, hq2, _⟩ := Finset.mem_filter.mp (hsubP hq1)
      exact Finset.mem_erase.mpr ⟨hq2, hqpf⟩
    · obtain ⟨hqpr, hq2, hsq⟩ := (hS q).mp hqS
      exact Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr
        ⟨hqpr, (dvd_pow_self q (by decide)).trans hsq, hn0⟩⟩
  refine ⟨hSne, hsubP, ?_⟩
  calc (2 ^ a + 1).primeFactors.card + S.card
      = ((2 ^ a + 1).primeFactors ∪ S).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (n.primeFactors.erase 2).card := Finset.card_le_card hsubU
    _ = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum hge1
    _ = a + 1 := hsum2.symm
