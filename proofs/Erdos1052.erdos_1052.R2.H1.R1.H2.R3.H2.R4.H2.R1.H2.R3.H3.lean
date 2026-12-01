import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1_H2_R3

open Finset

private lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ Nat.Coprime d (n / d) := by
  simp [Nat.mem_divisors, and_assoc]

private lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv]
  exact ⟨dvd_refl n, hn, by rw [Nat.div_self (Nat.pos_of_ne_zero hn)]; exact Nat.coprime_one_right n⟩

private lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd1, hdn⟩, hdvd, hcop⟩
    exact ⟨Nat.ne_of_lt hdn, ⟨hdvd, by omega⟩, hcop⟩
  · rintro ⟨hne, ⟨hdvd, hn0⟩, hcop⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn0 (zero_dvd_iff.mp hdvd)
    have hdle : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
    exact ⟨⟨Nat.pos_of_ne_zero hd0, lt_of_le_of_ne hdle hne⟩, hdvd, hcop⟩

private lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private lemma factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

private lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

private lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

private lemma unitary_product_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n ∧
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  obtain ⟨hsum, hpos⟩ := hn
  have hne : n ≠ 0 := hpos.ne'
  have htot : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    have h1 : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
        (∑ d ∈ Erdos1052.properUnitaryDivisors n, d) + n := by
      rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hne)]
    omega
  have hprod : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
      (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hne))
      (fun S hS => ppart_mem_udiv hne (Finset.mem_powerset.mp hS))
      (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
      (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
      (fun d hd => eq_ppart_of_mem_udiv hd)
  refine ⟨hpos, hprod.symm.trans htot, (eq_ppart_of_mem_udiv (self_mem_udiv hne)).symm⟩

private lemma two_mem_primeFactors_of_up {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  obtain ⟨hpos, hprod, hself⟩ := unitary_product_eq hn
  by_contra h2
  have hfac2 : n.factorization 2 = 0 := by
    by_contra hne
    exact h2 (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne)
  have h2n_fac : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, hfac2]
  have hcard_le : n.primeFactors.card ≤ 1 := by
    have hfac_eq := congrArg (fun m => m.factorization 2) hprod
    have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply, h2n_fac] at hfac_eq
    have hge : n.primeFactors.card ≤
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
      calc n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
        _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hp)
          have hodd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
          have hpow : p ^ n.factorization p % 2 = 1 := by rw [Nat.pow_mod, hodd]; norm_num
          have h2d : 2 ∣ 1 + p ^ n.factorization p := Nat.dvd_of_mod_eq_zero (by omega)
          exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).1 h2d
    omega
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
  rcases hcases with hc0 | hc1
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc0
    rw [hemp, Finset.prod_empty] at hprod hself
    omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
    rw [hp_eq, Finset.prod_singleton] at hprod hself
    have hmem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hpp := Nat.prime_of_mem_primeFactors hmem
    have he1 : 1 ≤ n.factorization p := by
      have : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hmem)
      omega
    have hge2 : 2 ≤ p ^ n.factorization p := by
      calc 2 ≤ p := hpp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos he1
    omega


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1_H2_R3.H3 := by
  intro n hn
  obtain ⟨hpos, hprod, -⟩ := unitary_product_eq hn
  have h2mem := two_mem_primeFactors_of_up hn
  have h2n_fac : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]; omega
  have hfac_eq := congrArg (fun m => m.factorization 2) hprod
  have hne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply, h2n_fac,
      ← Finset.add_sum_erase _ _ h2mem] at hfac_eq
  have hsum_le : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ≤
      n.factorization 2 + 1 := by omega
  set E := n.primeFactors.erase 2
  set Q := E.filter (fun p => n.factorization p = 1 ∧ p % 4 = 3)
  set R := E.filter (fun p => ¬ (n.factorization p = 1 ∧ p % 4 = 3))
  have hQ_eq : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3) = Q := by
    ext p
    simp only [Q, E, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h2, h1⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h2, h1, h3, h4⟩⟩
  rw [hQ_eq]
  have hge1 : ∀ p ∈ E, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hodd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
    have hpow : p ^ n.factorization p % 2 = 1 := by rw [Nat.pow_mod, hodd]; norm_num
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mod_eq_zero (by omega))
  have hge2 : ∀ p ∈ Q, 2 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨_, he1, hp4⟩ := Finset.mem_filter.mp hp
    rw [he1, pow_one]
    have h4d : 2 ^ 2 ∣ 1 + p := Nat.dvd_of_mod_eq_zero (by omega)
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h4d
  have hsplit : ∑ p ∈ E, (1 + p ^ n.factorization p).factorization 2 =
      (∑ p ∈ Q, (1 + p ^ n.factorization p).factorization 2) +
      (∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2) :=
    (Finset.sum_filter_add_sum_filter_not E (fun p => n.factorization p = 1 ∧ p % 4 = 3)
      (fun p => (1 + p ^ n.factorization p).factorization 2)).symm
  have hcsplit : Q.card + R.card = E.card := by
    simpa [Q, R] using Finset.sum_filter_add_sum_filter_not E (fun p => n.factorization p = 1 ∧ p % 4 = 3) (fun _ => (1 : ℕ))
  have hs1 : 2 * Q.card ≤ ∑ p ∈ Q, (1 + p ^ n.factorization p).factorization 2 := by
    calc 2 * Q.card = ∑ _p ∈ Q, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ Q, (1 + p ^ n.factorization p).factorization 2 := Finset.sum_le_sum hge2
  have hs2 : R.card ≤ ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 := by
    calc R.card = ∑ _p ∈ R, 1 := by simp
      _ ≤ ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum (fun p hp => hge1 p (Finset.mem_filter.mp hp).1)
  have hsum_le' : ∑ p ∈ E, (1 + p ^ n.factorization p).factorization 2 ≤ n.factorization 2 + 1 := hsum_le
  omega
