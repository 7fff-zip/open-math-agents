import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private lemma even_up {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 1 ≤ padicValNat 2 n := by
  have hpos := hn.2
  by_contra h0
  have h2 : ¬ 2 ∣ n := fun hd => by
    have := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp hd
    rw [Nat.factorization_def n Nat.prime_two] at this; omega
  have hflt : n.primeFactors.filter (· ≠ 2) = n.primeFactors :=
    Finset.filter_eq_self.mpr fun p hp hp2 => absurd (hp2 ▸ Nat.dvd_of_mem_primeFactors hp) h2
  have hc := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  rw [hflt, Nat.eq_zero_of_not_pos h0] at hc
  have hne1 : n ≠ 1 := by
    rintro rfl; simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  have hc1 : n.primeFactors.card = 1 :=
    le_antisymm hc (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega)))
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc1
  have hbal := prod_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hpos.ne'
  rw [hq, Finset.prod_singleton] at hbal hself; omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2.H1 := by
  intro n hn
  set a := padicValNat 2 n
  have ha1 : 1 ≤ a := even_up hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have haeq : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2m : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hge1 : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
    obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2).pow
      (n := n.factorization p)
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
  have hv2 := congrArg (fun m => m.factorization 2) (prod_eq_two_mul hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, haeq, ← Finset.add_sum_erase _ _ h2m, haeq] at hv2
  have hodd2 : (1 + 2 ^ a).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd => by
      have := (Nat.dvd_add_left (dvd_pow_self 2 (by omega : a ≠ 0))).mp hd; omega
  rw [hodd2, zero_add] at hv2
  exact ⟨ha1, by omega, hge1⟩
