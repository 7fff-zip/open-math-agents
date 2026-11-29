import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R3.H3.R1
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3_H3_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden): unitary divisor sum = ∏ (1 + p ^ e). -/

private lemma od_ppe (n : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.support_factorization]
  first
    | exact Nat.factorization_prod_pow_eq_self hn
    | exact Nat.prod_factorization_pow_eq_self hn

private lemma od_g_pf (e : ℕ → ℕ) : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, e p ≠ 0) →
    (∏ p ∈ T, p ^ e p).primeFactors = T := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert a T ha ih =>
    intro hT he
    have hap : a.Prime := hT a (Finset.mem_insert_self a T)
    have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have he' : ∀ p ∈ T, e p ≠ 0 := fun p hp => he p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Nat.primeFactors_mul (pow_ne_zero _ hap.ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hT' p hp).ne_zero),
      Nat.primeFactors_pow _ (he a (Finset.mem_insert_self a T)), hap.primeFactors, ih hT' he']
    exact (Finset.insert_eq a T).symm

private lemma od_usum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hPp : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hPe : ∀ p ∈ n.primeFactors, n.factorization p ≠ 0 := fun p hp => by
    have h := Nat.mem_primeFactors.mp hp
    exact (h.1.factorization_pos_of_dvd h.2.2 h.2.1).ne'
  have hU : ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d := by
    have hins : (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
        insert n (Erdos1052.properUnitaryDivisors n) := by
      unfold Erdos1052.properUnitaryDivisors
      rw [← Finset.Ico_insert_right hn, Finset.filter_insert,
        if_pos ⟨dvd_rfl, by rw [Nat.div_self hn]; exact Nat.coprime_one_right n⟩]
    rw [hins, Finset.sum_insert (by simp [Erdos1052.properUnitaryDivisors]), add_comm]
  have key : ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, p ^ n.factorization p =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d := by
    refine Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
      ?_ ?_ ?_ ?_ ?_
    · intro T hT
      try simp only [Finset.mem_coe] at hT ⊢
      have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      have hsd := Finset.prod_sdiff (f := fun p => p ^ n.factorization p) hT'
      rw [od_ppe n hn0] at hsd
      have hapos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
        Finset.prod_pos fun p hp => pow_pos (hPp p (hT' hp)).pos _
      have hdvd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := Dvd.intro_left _ hsd
      have hdiv : n / ∏ p ∈ T, p ^ n.factorization p =
          ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
        Nat.div_eq_of_eq_mul_left hapos hsd.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hapos, Nat.le_of_dvd hn hdvd⟩, hdvd, ?_⟩
      rw [hdiv]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hq' := Finset.mem_sdiff.mp hq
      exact Nat.coprime_pow_primes _ _ (hPp p (hT' hp)) (hPp q hq'.1)
        (fun h => hq'.2 (h ▸ hp))
    · intro d hd
      try simp only [Finset.mem_coe] at hd ⊢
      have hd' := Finset.mem_filter.mp hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hd'.2.1 hn0)
    · intro T hT
      try simp only [Finset.mem_coe] at hT
      have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      exact od_g_pf n.factorization T (fun p hp => hPp p (hT' hp)) (fun p hp => hPe p (hT' hp))
    · intro d hd
      try simp only [Finset.mem_coe] at hd
      obtain ⟨hd1, hdn, hcop⟩ := Finset.mem_filter.mp hd
      have hd1' := (Finset.mem_Icc.mp hd1).1
      have hd0 : d ≠ 0 := by omega
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdn) (by omega)).ne'
      have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
      have hfe : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
        intro p hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hnot : ¬ p ∣ n / d := by
          intro h
          have h1 := Nat.dvd_gcd hpd h
          rw [Nat.Coprime.gcd_eq_one hcop] at h1
          exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)
        conv_lhs => rw [hnd]
        rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
      calc ∏ p ∈ d.primeFactors, p ^ n.factorization p
          = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
            Finset.prod_congr rfl (fun p hp => by rw [hfe p hp])
        _ = d := od_ppe d hd0
    · intro T _
      rfl
  rw [hU, ← key, Finset.prod_one_add]

private lemma od_upf_iff : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  intro n
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [← od_usum n h2, h1]
    ring
  · rintro ⟨h2, h3⟩
    refine ⟨?_, h2⟩
    have := od_usum n h2
    omega

private lemma od_up_even (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ 2 ∣ n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by

  obtain ⟨hpos, hprod⟩ := (od_upf_iff n).mp hn
  refine ⟨hpos, ?_, hprod⟩
  by_contra h2
  have hodd : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have ho : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    rcases ho with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  have hc : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hodd
  have hv : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd h2]
  have hcard : n.primeFactors.card ≤ 1 := by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hc
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hpP⟩ := Finset.card_eq_one.mp h1
    have hp : p ∈ n.primeFactors := by rw [hpP]; exact Finset.mem_singleton_self p
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hn' := od_ppe n hpos.ne'
    rw [hpP, Finset.prod_singleton] at hprod hn'
    have h1n : n = 1 := by omega
    rw [h1n] at hpd
    exact hpp.one_lt.ne' (Nat.dvd_one.mp hpd)

theorem leaf : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3_H3_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3_H3_R1.H1
  intro n hn
  obtain ⟨hpos, h2, hprod⟩ := od_up_even n hn
  have hfd : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← hfd]
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hpos.ne'⟩
  have hapos : 0 < n.factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hpos.ne' h2
  refine ⟨hapos, ?_⟩
  have hd2n : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hprod]; exact Finset.dvd_prod_of_mem _ h2mem
  have hodd : Nat.Coprime (2 ^ n.factorization 2 + 1) 2 := by
    rw [Nat.coprime_two_right]
    rw [Nat.odd_add_one, Nat.not_odd_iff_even]
    exact (Nat.even_pow.mpr ⟨even_two, hapos.ne'⟩)
  have hdn : 2 ^ n.factorization 2 + 1 ∣ n := by
    rw [add_comm] at hd2n
    exact hodd.dvd_of_dvd_mul_left hd2n
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ n.factorization 2) := by
    have : Nat.Coprime (2 ^ n.factorization 2 + 1) 2 := hodd
    exact Nat.Coprime.pow_right _ this
  have key : 2 ^ n.factorization 2 + 1 ∣ 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) := by
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)]; exact hdn
  exact hcop.dvd_of_dvd_mul_left key

end ODStep_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3_H3_R1.H1 := ODStep_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3_H3_R1_H1.leaf
