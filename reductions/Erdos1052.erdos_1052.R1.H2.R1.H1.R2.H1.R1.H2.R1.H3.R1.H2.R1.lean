import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1

/-!
# Reduction of Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R1.H3.R1.H2

Every odd prime `p` dividing `1 + z ^ n.factorization z` for a repeated odd prime factor `z ∈ S`
of a unitary perfect number `n`, with `¬ p ∣ n.factorization z` and the Wieferich congruence
`z ^ (p - 1) ≡ 1 [MOD p ^ 2]`, satisfies:
1. `p ^ 2 ∣ 1 + z ^ n.factorization z` (by `square_shift_of_wieferich`), hence `p ^ 2 ∣ 2 * n`
   by the unitary-perfect product identity `∏ q ∈ n.primeFactors, (1 + q ^ v_q(n)) = 2 * n`,
   and therefore `p ∈ S` (so the entire `biUnion` over shift `primeFactors` is contained in `S`).
2. `p ≠ z` and `2 ^ (padicValNat 2 (n.factorization z) + 1) ∣ p - 1` (by the multiplicative order
   of `z` modulo `p`).

We split this subset of `S` by the parity of the witness exponent `n.factorization z`:
- `H1`: even exponent `Even (n.factorization z)` (forcing `4 ∣ p - 1` and
  `2 ^ (padicValNat 2 (n.factorization z) + 1) ∣ p - 1`).
- `H2`: odd exponent `Odd (n.factorization z)` (with `3 ≤ n.factorization z`).
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R1.H3.R1.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1_H2_R1

open scoped BigOperators Classical

private lemma two_pow_succ_padicValNat_dvd_pred {p z e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he0 : e ≠ 0) (hd : p ∣ 1 + z ^ e) :
    2 ^ (padicValNat 2 e + 1) ∣ p - 1 := by
  have hpz : ¬ p ∣ z := by
    intro h
    have hz : p ∣ z ^ e := h.trans (dvd_pow_self z he0)
    exact hp.not_dvd_one ((Nat.dvd_add_left hz).mp hd)
  let x : ZMod p := z
  have : Fact p.Prime := ⟨hp⟩
  have hneg : x ^ e = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (1 + z ^ e) p).mpr hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_right h0
  have h2e : x ^ (2 * e) = 1 := by
    rw [mul_comm, pow_mul, hneg]
    ring
  have hne1 : x ^ e ≠ 1 := by
    rw [hneg]
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by
        calc (1 : ZMod p) + 1 = -1 + 1 := congrArg (· + 1) h.symm
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using this
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd2
    have hge : 2 ≤ p := hp.two_le
    exact hp2 (le_antisymm hle hge)
  have hx0 : x ≠ 0 := by
    intro h
    exact hpz ((ZMod.natCast_eq_zero_iff z p).mp h)
  have hfermat : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  set d := orderOf x
  have hd_2e : d ∣ 2 * e := orderOf_dvd_of_pow_eq_one h2e
  have hd_ne : ¬ d ∣ e := fun h => hne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hd_p : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hd0 : d ≠ 0 := fun h => by
    rw [h, zero_dvd_iff] at hd_2e
    omega
  have h2e0 : 2 * e ≠ 0 := by omega
  have hlt : e.factorization 2 < d.factorization 2 := by
    by_contra hle
    have hle' : d.factorization 2 ≤ e.factorization 2 := Nat.not_lt.mp hle
    have hfac : d.factorization ≤ e.factorization := by
      intro q
      by_cases hq2 : q = 2
      · subst hq2; exact hle'
      · have h1 := (Nat.factorization_le_iff_dvd hd0 h2e0).mpr hd_2e q
        rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) he0, Finsupp.add_apply] at h1
        have hq0 : (2 : ℕ).factorization q = 0 := by
          rw [Nat.Prime.factorization Nat.prime_two]
          exact Finsupp.single_eq_of_ne (by omega)
        omega
    exact hd_ne ((Nat.factorization_le_iff_dvd hd0 he0).mp hfac)
  have hpad : padicValNat 2 e + 1 ≤ d.factorization 2 := by
    rw [← Nat.factorization_def e Nat.prime_two]
    omega
  have hpow_dvd : 2 ^ (padicValNat 2 e + 1) ∣ d :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hd0).mpr hpad
  exact hpow_dvd.trans hd_p

private lemma mem_S_of_wieferich_shift {n z p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hz : z ∈ S) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 1 + z ^ n.factorization z)
    (hw : z ^ (p - 1) ≡ 1 [MOD p ^ 2]) :
    p ∈ S ∧ p ≠ z ∧ p ^ 2 ∣ 1 + z ^ n.factorization z := by
  have hd' : p ∣ z ^ n.factorization z + 1 := by rwa [add_comm] at hd
  have hsq : p ^ 2 ∣ 1 + z ^ n.factorization z := by
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1.square_shift_of_wieferich
      hp hp2 hd' hw
    rwa [add_comm] at h
  have hz_prop := (hS z).mp hz
  have hn0 : n ≠ 0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have hz_mem : z ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hz_prop.1, dvd_trans (dvd_pow_self z (by decide : (2 : ℕ) ≠ 0)) hz_prop.2.2, hn0⟩
  have hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hshift_dvd : 1 + z ^ n.factorization z ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ hz_mem
  have hp2_dvd_2n : p ^ 2 ∣ 2 * n := hsq.trans hshift_dvd
  have hcop : (p ^ 2).Coprime 2 :=
    ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left 2
  have hp2_dvd_n : p ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hp2_dvd_2n
  have hpS : p ∈ S := (hS p).mpr ⟨hp, hp2, hp2_dvd_n⟩
  have he_ge : 2 ≤ n.factorization z :=
    (hz_prop.1.pow_dvd_iff_le_factorization hn0).mp hz_prop.2.2
  have hpz : p ≠ z := by
    intro h
    subst h
    have hzd : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
    exact hp.not_dvd_one ((Nat.dvd_add_left hzd).mp hd)
  exact ⟨hpS, hpz, hsq⟩

/-- Repeated odd prime factors of `n` hit by an even-exponent Wieferich shift from `S`. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (S.filter (fun p => 4 ∣ p - 1 ∧ ∃ z ∈ S, p ≠ z ∧ Even (n.factorization z) ∧
      2 ^ (padicValNat 2 (n.factorization z) + 1) ∣ p - 1 ∧
      p ^ 2 ∣ 1 + z ^ n.factorization z ∧ ¬ p ∣ n.factorization z ∧
      z ^ (p - 1) ≡ 1 [MOD p ^ 2])).card ≤ K

/-- Repeated odd prime factors of `n` hit by an odd-exponent (`≥ 3`) Wieferich shift from `S`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (S.filter (fun p => ∃ z ∈ S, p ≠ z ∧ Odd (n.factorization z) ∧
      3 ≤ n.factorization z ∧ p ^ 2 ∣ 1 + z ^ n.factorization z ∧
      ¬ p ∣ n.factorization z ∧ z ^ (p - 1) ≡ 1 [MOD p ^ 2])).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1.H2 := by
  rintro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩
  refine ⟨K₁ + K₂, ?_⟩
  intro n hn hns S hS hbad
  let V := S.biUnion (fun z => (1 + z ^ n.factorization z).primeFactors.filter
    (fun p => p ≠ 2 ∧ ¬ p ∣ n.factorization z ∧ z ^ (p - 1) ≡ 1 [MOD p ^ 2]))
  let A := S.filter (fun p => 4 ∣ p - 1 ∧ ∃ z ∈ S, p ≠ z ∧ Even (n.factorization z) ∧
    2 ^ (padicValNat 2 (n.factorization z) + 1) ∣ p - 1 ∧
    p ^ 2 ∣ 1 + z ^ n.factorization z ∧ ¬ p ∣ n.factorization z ∧
    z ^ (p - 1) ≡ 1 [MOD p ^ 2])
  let B := S.filter (fun p => ∃ z ∈ S, p ≠ z ∧ Odd (n.factorization z) ∧
    3 ≤ n.factorization z ∧ p ^ 2 ∣ 1 + z ^ n.factorization z ∧
    ¬ p ∣ n.factorization z ∧ z ^ (p - 1) ≡ 1 [MOD p ^ 2])
  have hsub : V ⊆ A ∪ B := by
    intro p hpV
    simp only [V, Finset.mem_biUnion, Finset.mem_filter] at hpV
    rcases hpV with ⟨z, hzS, hp_pf, hp2, hndvd, hw⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hd : p ∣ 1 + z ^ n.factorization z := Nat.dvd_of_mem_primeFactors hp_pf
    have hn0 : n ≠ 0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
    have hz_prop := (hS z).mp hzS
    have he_ge : 2 ≤ n.factorization z :=
      (hz_prop.1.pow_dvd_iff_le_factorization hn0).mp hz_prop.2.2
    have he0 : n.factorization z ≠ 0 := by omega
    obtain ⟨hpS, hpz, hsq⟩ := mem_S_of_wieferich_shift hn hS hzS hp hp2 hd hw
    have h2pow : 2 ^ (padicValNat 2 (n.factorization z) + 1) ∣ p - 1 :=
      two_pow_succ_padicValNat_dvd_pred hp hp2 he0 hd
    rw [Finset.mem_union]
    rcases Nat.even_or_odd (n.factorization z) with heven | hodd
    · left
      simp only [A, Finset.mem_filter]
      have h2dvd : 2 ∣ n.factorization z := even_iff_two_dvd.mp heven
      have hpad_pos : 1 ≤ padicValNat 2 (n.factorization z) := by
        rw [← Nat.factorization_def _ Nat.prime_two]
        exact Nat.prime_two.factorization_pos_of_dvd he0 h2dvd
      have h4 : 4 ∣ p - 1 := by
        have h4_le : 2 ^ 2 ∣ 2 ^ (padicValNat 2 (n.factorization z) + 1) :=
          Nat.pow_dvd_pow 2 (by omega)
        exact (by norm_num : 4 = 2 ^ 2) ▸ h4_le.trans h2pow
      exact ⟨hpS, h4, z, hzS, hpz, heven, h2pow, hsq, hndvd, hw⟩
    · right
      simp only [B, Finset.mem_filter]
      have he3 : 3 ≤ n.factorization z := by
        obtain ⟨m, hm⟩ := hodd
        omega
      exact ⟨hpS, z, hzS, hpz, hodd, he3, hsq, hndvd, hw⟩
  have hcard : V.card ≤ A.card + B.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  have hA : A.card ≤ K₁ := by convert hK₁ n hn hns S hS hbad
  have hB : B.card ≤ K₂ := by convert hK₂ n hn hns S hS hbad
  exact (by convert hcard : _ ≤ A.card + B.card).trans (Nat.add_le_add hA hB)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1_H2_R1
