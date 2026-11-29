import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1

lemma odd_pow_two_dvd_one_add {a k : ℕ} (hodd : Odd a) (hk : 0 < k) : 2 ∣ 1 + a ^ k := by
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [hj, pow_succ]
  have hoo : Odd (a ^ j * a) := hodd.pow.mul hodd
  obtain ⟨t, ht⟩ := hoo
  exact ⟨t + 1, by omega⟩

lemma pow_card_dvd_prod (s : Finset ℕ) (n : ℕ) (hn : 0 < n)
    (h1 : ∀ p ∈ s, p ∈ n.primeFactors) :
    2 ^ (s.filter (fun p => p ≠ 2)).card ∣ ∏ p ∈ s, (1 + p ^ n.factorization p) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      have h1t : ∀ p ∈ t, p ∈ n.primeFactors := fun p hp => h1 p (Finset.mem_insert_of_mem hp)
      have hmem : a ∈ n.primeFactors := h1 a (Finset.mem_insert_self a t)
      have hprime : a.Prime := (Nat.mem_primeFactors.mp hmem).1
      have hdvd : a ∣ n := (Nat.mem_primeFactors.mp hmem).2.1
      have hkpos : 0 < n.factorization a := Nat.Prime.factorization_pos_of_dvd hprime (by omega) hdvd
      by_cases hne2 : a = 2
      · subst hne2
        rw [Finset.filter_insert]
        simp only [ne_eq, not_true_eq_false, if_false]
        exact dvd_mul_of_dvd_right (ih h1t) _
      · rw [Finset.filter_insert, if_pos hne2, Finset.card_insert_of_notMem (by simp [ha])]
        rw [pow_succ, mul_comm (2 ^ (t.filter fun p => p ≠ 2).card) 2]
        exact mul_dvd_mul (odd_pow_two_dvd_one_add (hprime.odd_of_ne_two hne2) hkpos) (ih h1t)

lemma card_le_main (n : ℕ) (hn : 0 < n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  classical
  have herase : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2) := by
    ext x
    simp [Finset.mem_erase, Finset.mem_filter]
    tauto
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← hprod, herase]
    exact pow_card_dvd_prod n.primeFactors n hn (fun p hp => hp)
  have hfac : (2 * n).factorization 2 = 1 + n.factorization 2 := by
    rw [Nat.factorization_mul (by norm_num) (by omega : n ≠ 0)]
    simp [Nat.Prime.factorization_self (by norm_num : Nat.Prime 2)]
  have hle : (n.primeFactors.erase 2).card ≤ (2 * n).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 2) (by omega : 2 * n ≠ 0)).mp hdvd
  omega

lemma balance_of_unitary_perfect (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  exact hsum

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1.H1 := by
  intro n hn
  exact card_le_main n hn.2 (balance_of_unitary_perfect n hn)
