import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1
import Mathlib

/-- If an odd prime `q` divides `1 + 2 ^ a` with `a ≠ 0`, then `2 ^ (v₂ a + 1)` divides `q - 1`:
the class of `2 ^ (a / 2 ^ v₂ a)` has order exactly `2 ^ (v₂ a + 1)` in `(ZMod q)ˣ`. -/
theorem two_pow_dvd_sub_one_of_dvd {q a : ℕ} (hq : q.Prime) (hd : q ∣ 1 + 2 ^ a) (ha : a ≠ 0) :
    2 ^ (a.factorization 2 + 1) ∣ q - 1 := by
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h1 : (2 : ℕ) ∣ 2 ^ a := dvd_pow_self 2 ha
    have h2 : (2 : ℕ) ∣ 1 := (Nat.dvd_add_left h1).mp hd
    omega
  have hq3 : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm hq2)
  have : Fact (2 < q) := ⟨hq3⟩
  have hat : 2 ^ a.factorization 2 * (a / 2 ^ a.factorization 2) = a :=
    Nat.ordProj_mul_ordCompl_eq_self a 2
  have hm1 : (2 : ZMod q) ^ a = -1 := by
    have h0 : ((1 + 2 ^ a : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    linear_combination h0
  have hx1 : ((2 : ZMod q) ^ (a / 2 ^ a.factorization 2)) ^ (2 ^ a.factorization 2) = -1 := by
    rw [← pow_mul, mul_comm, hat, hm1]
  have hord : orderOf ((2 : ZMod q) ^ (a / 2 ^ a.factorization 2)) = 2 ^ (a.factorization 2 + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hx1]; exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, hx1]; norm_num
  have hx0 : (2 : ZMod q) ^ (a / 2 ^ a.factorization 2) ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hx1
    have h10 : (1 : ZMod q) = 0 := by linear_combination hx1
    exact one_ne_zero h10
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hx0

/-- If `p ≡ 2 (mod 3)` and `e` is odd, then `3 ∣ 1 + p ^ e`. -/
theorem three_dvd_one_add_pow {p e : ℕ} (hp : p % 3 = 2) (he : Odd e) : 3 ∣ 1 + p ^ e := by
  rw [← ZMod.natCast_eq_zero_iff]
  have hp' : (p : ZMod 3) = -1 := by
    rw [← ZMod.natCast_mod, hp]
    decide
  push_cast
  rw [hp', he.neg_one_pow]
  ring

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1.H3 := by
  intro n hn ha1
  obtain ⟨hpos, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_of_isUnitaryPerfect hn
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2] at hprod
  have hodd : Odd (1 + 2 ^ n.factorization 2) := by
    obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨n.factorization 2 - 1, by omega⟩
    rw [hk, pow_succ]
    exact ⟨2 ^ k, by ring⟩
  have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 * 2 ^ n.factorization 2) := by
    rw [← pow_succ']
    exact Nat.Coprime.pow_right _ hodd.coprime_two_right
  have hn2 := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hdvd : 1 + 2 ^ n.factorization 2 ∣
      (2 * 2 ^ n.factorization 2) * (n / 2 ^ n.factorization 2) := by
    refine ⟨∏ x ∈ n.primeFactors.erase 2, (1 + x ^ n.factorization x), ?_⟩
    rw [mul_assoc, hn2]
    exact hprod.symm
  have hm : 1 + 2 ^ n.factorization 2 ∣ n / 2 ^ n.factorization 2 :=
    Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd
  refine ⟨fun q hq hqd => ⟨two_pow_dvd_sub_one_of_dvd hq hqd (by omega), ?_⟩, ?_⟩
  · have hqn : q ∣ n := (hqd.trans hm).trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hqd)
    exact Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hpos.ne'⟩⟩
  · have hP0 : ∀ x ∈ n.primeFactors.erase 2, 1 + x ^ n.factorization x ≠ 0 := fun x _ => by omega
    have hfac := congrArg (fun m => m.factorization 3) hprod
    have hA0 : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
    rw [Nat.factorization_mul hA0 (Finset.prod_ne_zero_iff.mpr hP0),
      Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod hP0, Finsupp.finsetSum_apply,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2)] at hfac
    have hge : ((n.primeFactors.erase 2).filter
        (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
        ∑ x ∈ n.primeFactors.erase 2, (1 + x ^ n.factorization x).factorization 3 := by
      rw [Finset.card_eq_sum_ones]
      calc ∑ x ∈ (n.primeFactors.erase 2).filter
            (fun p => p % 3 = 2 ∧ Odd (n.factorization p)), 1
          ≤ ∑ x ∈ (n.primeFactors.erase 2).filter
            (fun p => p % 3 = 2 ∧ Odd (n.factorization p)),
              (1 + x ^ n.factorization x).factorization 3 := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hx' := Finset.mem_filter.mp hx
            exact (Nat.prime_three.dvd_iff_one_le_factorization (hP0 x hx'.1)).mp
              (three_dvd_one_add_pow hx'.2.1 hx'.2.2)
        _ ≤ ∑ x ∈ n.primeFactors.erase 2, (1 + x ^ n.factorization x).factorization 3 :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
