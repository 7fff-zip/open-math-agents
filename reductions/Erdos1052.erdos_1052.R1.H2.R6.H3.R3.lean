import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6

/-! Write the two-adic exponent as qb. For b at most three, Fermat gives
q at most nine. Otherwise primitive divisors at both even indices
2b and 2qb give prime factors of the unitary perfect number. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R3

/-- Base-two primitive divisor theorem at even indices greater than six.
A primitive divisor at index 2d divides the plus factor. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 < d → ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ d + 1 ∧
    orderOf (2 : ZMod p) = 2 * d

/-- Bound the number of components in the presence of primes of orders
2b and 2qb, where qb is the two-adic exponent and q divides the lower
plus factor. The two order witnesses are distinct, and the higher one
is also distinct from q since its order exceeds q. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n q b p r : ℕ, Erdos1052.IsUnitaryPerfect n →
    q.Prime → q ≠ 2 → 3 < b → padicValNat 2 n = q * b →
    q ∣ 2 ^ b + 1 → p ∈ n.primeFactors → r ∈ n.primeFactors →
    orderOf (2 : ZMod p) = 2 * b → orderOf (2 : ZMod r) = 2 * (q * b) →
    n.primeFactors.card ≤ K

lemma seed_mem {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n ≠ 0) (hp : p.Prime) (hd : p ∣ 2 ^ padicValNat 2 n + 1) :
    p ∈ n.primeFactors := by
  have htwo : 2 ∣ n := (dvd_pow_self 2 ha).trans pow_padicValNat_dvd
  have hm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, hn.2.ne'⟩
  have hprod := Finset.dvd_prod_of_mem (fun s => 1 + s ^ n.factorization s) hm
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
    Nat.factorization_def n Nat.prime_two, add_comm 1] at hprod
  refine Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_mul.mp (hd.trans hprod)).resolve_left ?_, hn.2.ne'⟩
  intro ht
  have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ht
  subst p
  have heven := dvd_pow_self 2 ha
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6.H3 := by
  rintro hprim ⟨K, hK⟩
  have hfin := (Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hfin.image (padicValNat 2)).bddAbove
  refine ⟨max 27 A, ?_⟩
  intro n q hn hq hodd hqa hsq
  obtain ⟨b, he⟩ := hqa
  have := Fact.mk hq
  have hd := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hsq
  have hb : q ∣ 2 ^ b + 1 := by
    rw [he] at hd
    rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
    push_cast at hd ⊢
    rwa [mul_comm q b, pow_mul, ZMod.pow_card] at hd
  by_cases hsmall : b ≤ 3
  · have hle : 2 ^ b ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hsmall
    have hqle := Nat.le_of_dvd (by positivity) hb
    have hmul := Nat.mul_le_mul (show q ≤ 9 by omega) hsmall
    exact he.le.trans (hmul.trans (le_max_left _ _))
  have hbl : 3 < b := by omega
  have hlarge : 3 < q * b := hbl.trans_le (Nat.le_mul_of_pos_left _ hq.pos)
  have ha : padicValNat 2 n ≠ 0 := by omega
  obtain ⟨p, hp, hpd, hpo⟩ := hprim b hbl
  obtain ⟨r, hr, hrd, hro⟩ := hprim (q * b) hlarge
  have hdiv : 2 ^ b + 1 ∣ 2 ^ (q * b) + 1 := by
    simpa only [one_pow, ← pow_mul, Nat.mul_comm b q] using
      (hq.odd_of_ne_two hodd).nat_add_dvd_pow_add_pow (2 ^ b) 1
  have hpm := seed_mem hn ha hp (he ▸ hpd.trans hdiv)
  have hrm := seed_mem hn ha hr (he ▸ hrd)
  have hcount := hK n q b p r hn hq hodd hbl he hb hpm hrm hpo hro
  apply le_trans _ (le_max_right 27 A)
  exact hA ⟨n, Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr hcount) ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R3
