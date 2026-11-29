import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1

/-!
If the binary exponent is 4 times an odd number, the seed 17 forces a repeated
prime below 128. Three further residue classes force a specified seed prime to
have even multiplicity in the odd part. The last case has binary exponent
divisible by 64.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3 (prod_eq_two_mul_up)

private lemma exponent_one_of_small {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hlarge : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp128 : p < 128) (hpd : p ∣ n) :
    n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn.2.ne' hpd
  by_contra hne
  have hsq := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega : 2 ≤ n.factorization p)
  exact (not_le_of_gt hp128) (hlarge p ((hS p).mpr ⟨hp, hp2, hsq⟩)).1

private lemma component_dvd {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpd : p ∣ n) (hr : r.Coprime 2)
    (hd : r ∣ 1 + p ^ n.factorization p) : r ∣ n := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hpd, hn.2.ne'⟩
  have hprod := Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hm
  exact hr.dvd_of_dvd_mul_left ((prod_eq_two_mul_up hn) ▸ hd.trans hprod)

private lemma two_components_dvd {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ n) (hqd : q ∣ n) (hpq : p ≠ q)
    (hdp : 3 ∣ 1 + p ^ n.factorization p) (hdq : 3 ∣ 1 + q ^ n.factorization q) :
    3 ^ 2 ∣ n := by
  let f := fun t => 1 + t ^ n.factorization t
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpd, hn.2.ne'⟩
    · have := Finset.mem_singleton.mp ht
      subst t
      exact Nat.mem_primeFactors.mpr ⟨hq, hqd, hn.2.ne'⟩
  have hprod : f p * f q ∣ ∏ t ∈ n.primeFactors, f t := by
    simpa [hpq] using Finset.prod_dvd_prod_of_subset {p, q} n.primeFactors f hsub
  have h : 3 ^ 2 ∣ ∏ t ∈ n.primeFactors, f t :=
    (by simpa [pow_two] using mul_dvd_mul hdp hdq : 3 ^ 2 ∣ f p * f q).trans hprod
  exact (by decide : (3 ^ 2 : ℕ).Coprime 2).dvd_of_dvd_mul_left ((prod_eq_two_mul_up hn) ▸ h)

private lemma seed_dvd {a k : ℕ} (hk : k ∣ a) (hnext : ¬ 2 * k ∣ a) :
    2 ^ k + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨m, rfl⟩ := hk
  have hm : Odd m := by
    by_contra hodd
    obtain ⟨t, ht⟩ := (Nat.not_odd_iff_even.mp hodd).two_dvd
    apply hnext
    exact ⟨t, by rw [ht]; ac_rfl⟩
  simpa [pow_mul] using (hm.nat_add_dvd_pow_add_pow (x := 2 ^ k) (y := 1))

private lemma forward_of_odd {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpd : p ∣ n) (hr : r.Coprime 2)
    (hd : r ∣ 1 + p) (he : Odd (n.factorization p)) : r ∣ n := by
  apply component_dvd hn hp hpd hr
  exact hd.trans (by simpa using (he.nat_add_dvd_pow_add_pow (x := 1) (y := p)))

set_option maxRecDepth 4096 in
private lemma prime_65537 : Nat.Prime 65537 := by norm_num

/-- The class with binary exponent 8 modulo 16 forces the 257-component to be an even power. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    2101 / 2097 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    8 ∣ padicValNat 2 n → ¬ 16 ∣ padicValNat 2 n →
    257 ∈ S → Even (n.factorization 257) → S.card ≤ 254 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 16 = 1 ∧ q ∣ n) →
    padicValNat 2 n ≤ A

/-- The class with binary exponent 16 modulo 32 forces the 65537-component to be an even power. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    2101 / 2097 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    16 ∣ padicValNat 2 n → ¬ 32 ∣ padicValNat 2 n →
    65537 ∈ S → Even (n.factorization 65537) → S.card ≤ 65534 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 16 = 1 ∧ q ∣ n) →
    padicValNat 2 n ≤ A

/-- The class with binary exponent 32 modulo 64 forces the 641-component to be an even power. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    2101 / 2097 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    32 ∣ padicValNat 2 n → ¬ 64 ∣ padicValNat 2 n →
    641 ∈ S → Even (n.factorization 641) → S.card ≤ 638 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 16 = 1 ∧ q ∣ n) →
    padicValNat 2 n ≤ A

/-- The remaining binary exponents are positive multiples of 64. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    2101 / 2097 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    64 ≤ padicValNat 2 n → 64 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 16 = 1 ∧ q ∣ n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1.H3 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩ ⟨A₃, h₃⟩ ⟨A₄, h₄⟩
  refine ⟨max (max A₁ A₂) (max A₃ A₄), ?_⟩
  intro n hn S hS hcard hlarge hweight ha hfour hbudget hseed
  have hsmall := fun p => exponent_one_of_small hn hS hlarge (p := p)
  have hno3 : ¬ 3 ^ 2 ∣ n := by
    intro hd
    have hmem := (hS 3).mpr ⟨by decide, by decide, hd⟩
    have := (hlarge 3 hmem).1
    omega
  have hget {p k : ℕ} (hp : p.Prime) (hpk : p ∣ 2 ^ k + 1)
      (hk : k ∣ padicValNat 2 n) (hk' : ¬ 2 * k ∣ padicValNat 2 n) : p ∣ n :=
    (hseed p hp (hpk.trans (seed_dvd hk hk'))).2
  have hmem_of_even {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ n)
      (he : Even (n.factorization p)) : p ∈ S := by
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' hd
    obtain ⟨k, hk⟩ := he
    exact (hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  have h8 : 8 ∣ padicValNat 2 n := by
    by_contra h8
    have hd := hget (p := 17) (k := 4) (by decide) (by decide) hfour h8
    have he := hsmall 17 (by decide) (by decide) (by decide) hd
    apply hno3
    apply component_dvd hn (p := 17) (by decide) hd (by decide)
    rw [he]
    decide
  by_cases h16 : 16 ∣ padicValNat 2 n
  · by_cases h32 : 32 ∣ padicValNat 2 n
    · by_cases h64 : 64 ∣ padicValNat 2 n
      · have ha64 := Nat.le_of_dvd (by omega : 0 < padicValNat 2 n) h64
        exact (h₄ n hn S hS hcard hlarge hweight ha64 h64 hbudget hseed).trans
          ((le_max_right A₃ A₄).trans (le_max_right _ _))
      · have hp : Nat.Prime 641 := by norm_num
        have hd := hget (k := 32) hp (by decide) h32 h64
        have he : Even (n.factorization 641) := by
          by_contra he
          have h107 := forward_of_odd hn hp hd (by decide : Nat.Coprime 107 2)
            (by decide : 107 ∣ 1 + 641) (Nat.not_even_iff_odd.mp he)
          have hvaluation := hsmall 107 (by decide) (by decide) (by decide) h107
          apply hno3
          apply component_dvd hn (p := 107) (by decide) h107 (by decide)
          rw [hvaluation]
          decide
        have hm := hmem_of_even hp (by decide) hd he
        have hbound : S.card ≤ 638 := by have := (hlarge 641 hm).2; omega
        exact (h₃ n hn S hS hcard hlarge hweight h32 h64 hm he hbound hbudget hseed).trans
          ((le_max_left A₃ A₄).trans (le_max_right _ _))
    · have hd := hget (k := 16) prime_65537 (by decide) h16 h32
      have he : Even (n.factorization 65537) := by
        by_contra he
        exact hno3 (forward_of_odd hn prime_65537 hd (by decide)
          (by decide : 3 ^ 2 ∣ 1 + 65537) (Nat.not_even_iff_odd.mp he))
      have hm := hmem_of_even prime_65537 (by decide) hd he
      have hbound : S.card ≤ 65534 := by have := (hlarge 65537 hm).2; omega
      exact (h₂ n hn S hS hcard hlarge hweight h16 h32 hm he hbound hbudget hseed).trans
        ((le_max_right A₁ A₂).trans (le_max_left _ _))
  · have hp : Nat.Prime 257 := by norm_num
    have hd := hget (k := 8) hp (by decide) h8 h16
    have he : Even (n.factorization 257) := by
      by_contra he
      have ho := Nat.not_even_iff_odd.mp he
      have h43 := forward_of_odd hn hp hd (by decide : Nat.Coprime 43 2)
        (by decide : 43 ∣ 1 + 257) ho
      have h43e := hsmall 43 (by decide) (by decide) (by decide) h43
      have h11 : 11 ∣ n := by
        apply component_dvd hn (p := 43) (by decide) h43 (by decide)
        rw [h43e]
        decide
      have h11e := hsmall 11 (by decide) (by decide) (by decide) h11
      apply hno3
      apply two_components_dvd hn hp (by decide : Nat.Prime 11) hd h11 (by decide)
      · exact (by decide : 3 ∣ 1 + 257).trans
          (by simpa using (ho.nat_add_dvd_pow_add_pow (x := 1) (y := 257)))
      · rw [h11e]
        decide
    have hm := hmem_of_even hp (by decide) hd he
    have hbound : S.card ≤ 254 := by have := (hlarge 257 hm).2; omega
    exact (h₁ n hn S hS hcard hlarge hweight h8 h16 hm he hbound hbudget hseed).trans
      ((le_max_left A₁ A₂).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H3_R1
