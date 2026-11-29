import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1

/-!
# Modulo-3 ternary-valuation cap, `v_3(n) ≤ 1` elimination, and cyclotomic cofactor prime forcing

Reduction `Erdos1052.erdos_1052.R4.H2.R1.H2.R1` of `Erdos1052.erdos_1052.R4.H2.R1.H2`
(uniform upper bound on the number of odd-exponent repeated odd prime factors `q ^ e ∥ n`
with `3 ≤ e` and `Odd e` in a unitary perfect number `n`).

Classifying `q` modulo `3` (`q = 3`, `q % 3 = 2`, `q % 3 = 1`), we prove unconditionally:
1. **Exact ternary-valuation cap on `q ≡ 2 (mod 3)` (`card_two_mod_three_le_val_three`):**
   Every `q` with `q % 3 = 2` and `Odd e` satisfies `3 ∣ 1 + q`, hence `3 ∣ 1 + q ^ e`.
   Multiplying across `O₂(n)` yields `3 ^ |O₂(n)| ∣ 2 * n`, hence `|O₂(n)| ≤ n.factorization 3`.
   In particular, whenever `n.factorization 3 ≤ 1` (`9 ∤ n`), `|O₂(n)| ≤ 1` unconditionally!
2. **Cyclotomic cofactor prime forcing on `q ≡ 1 (mod 3)`
   (`exists_cofactor_prime_ge_five_of_one_mod_three`):**
   Every prime `q` with `q ≠ 2` and `q % 3 = 1` satisfies `7 ≤ q`. For `3 ≤ e` with `Odd e`,
   the odd quotient `t` in `1 + q ^ e = (1 + q) * t` satisfies `43 ≤ q ^ 2 - q + 1 ≤ t` and
   `¬ 3 ∣ t` (since `1 + q ^ e ≡ 2 (mod 3)`). Its least prime factor `r = t.minFac` is
   therefore a prime `r ∈ n.primeFactors` with `5 ≤ r`, `(1 + q) * r ≤ 1 + q ^ e`, and
   `r ∣ 1 + q ^ e`.
3. **Unconditional removal of `q = 3` (`≤ 1` prime).**

This splits `R4.H2.R1.H2` into:
- `H1`: `q ≡ 2 (mod 3)` odd-exponent repeated primes in `9`-divisible unitary perfect
  numbers (`2 ≤ n.factorization 3`, with `|O₂(n)| ≤ n.factorization 3`), and
- `H2`: `q ≡ 1 (mod 3)` odd-exponent repeated primes (`7 ≤ q`, `¬ 3 ∣ 1 + q ^ e`, each
  forcing a cofactor prime `r ∈ n.primeFactors` with `5 ≤ r` and `(1 + q) * r ≤ 1 + q ^ e`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1

open scoped BigOperators

lemma card_two_mod_three_le_val_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 3 = 2)).card ≤
      n.factorization 3 := by
  have hpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  let O₂ := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 3 = 2)
  have hsub : O₂ ⊆ n.primeFactors := Finset.filter_subset _ _
  have hdvd_O₂ : 3 ^ O₂.card ∣ ∏ q ∈ O₂, (1 + q ^ n.factorization q) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
    obtain ⟨hq_pf, hq2, _, hodd, hq3⟩ := Finset.mem_filter.mp hq
    have hodd_q : Odd q := (Nat.prime_of_mem_primeFactors hq_pf).odd_of_ne_two hq2
    obtain ⟨t, _, ht⟩ := OMA.R_Erdos1052_erdos_1052_R4_H2_R1.one_add_pow_odd_eq_mul_odd hodd_q hodd
    have h3_1q : 3 ∣ 1 + q := by omega
    rw [ht]
    exact dvd_mul_of_dvd_left h3_1q t
  have hdvd_2n : 3 ^ O₂.card ∣ 2 * n := by
    rw [← hbal]
    exact hdvd_O₂.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hcop : Nat.Coprime (3 ^ O₂.card) 2 := (by decide : Nat.Coprime 3 2).pow_left O₂.card
  have hdvd_n : 3 ^ O₂.card ∣ n := hcop.dvd_of_dvd_mul_left hdvd_2n
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hpos.ne').mp hdvd_n

lemma seven_le_of_prime_ne_two_mod_three_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hq3 : q % 3 = 1) : 7 ≤ q := by
  have h2 := hq.two_le
  have hne4 : q ≠ 4 := by rintro rfl; norm_num at hq
  omega

lemma not_three_dvd_one_add_pow_of_mod_three_one {q : ℕ} (hq3 : q % 3 = 1) (e : ℕ) :
    ¬ 3 ∣ 1 + q ^ e := by
  have hpow : q ^ e % 3 = 1 := by
    induction e with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hq3]
  intro hd
  have h0 : (1 + q ^ e) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, hpow] at h0
  omega

lemma exists_cofactor_prime_ge_five_of_one_mod_three {n q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hq_pf : q ∈ n.primeFactors)
    (hq2 : q ≠ 2) (he3 : 3 ≤ n.factorization q) (hodd : Odd (n.factorization q))
    (hq3 : q % 3 = 1) :
    7 ≤ q ∧ ¬ 3 ∣ 1 + q ^ n.factorization q ∧
      ∃ r ∈ n.primeFactors, 5 ≤ r ∧
        (1 + q) * r ≤ 1 + q ^ n.factorization q ∧
        r ∣ 1 + q ^ n.factorization q := by
  have hpos : 0 < n := hn.2
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  have hq7 : 7 ≤ q := seven_le_of_prime_ne_two_mod_three_one hq hq2 hq3
  have hnot3 : ¬ 3 ∣ 1 + q ^ n.factorization q :=
    not_three_dvd_one_add_pow_of_mod_three_one hq3 (n.factorization q)
  have hodd_q : Odd q := hq.odd_of_ne_two hq2
  obtain ⟨t, ht_odd, ht_eq⟩ :=
    OMA.R_Erdos1052_erdos_1052_R4_H2_R1.one_add_pow_odd_eq_mul_odd hodd_q hodd
  have hpow_le : 1 + q ^ 3 ≤ (1 + q) * t := by
    rw [← ht_eq]
    exact Nat.add_le_add_left (Nat.pow_le_pow_right hq.pos he3) 1
  have hcube_ge : (1 + q) * 7 ≤ 1 + q ^ 3 := by
    have hq2_ge : 49 ≤ q * q := Nat.mul_le_mul hq7 hq7
    have hq3_ge : 49 * q ≤ q ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right q hq2_ge
    omega
  have ht_ge7 : 7 ≤ t := by
    have hmul : (1 + q) * 7 ≤ (1 + q) * t := hcube_ge.trans hpow_le
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have ht_ne1 : t ≠ 1 := by omega
  let r : ℕ := t.minFac
  have hr_prime : r.Prime := Nat.minFac_prime ht_ne1
  have hr_dvd_t : r ∣ t := Nat.minFac_dvd t
  have hr_le_t : r ≤ t := Nat.le_of_dvd (by omega) hr_dvd_t
  have hr_ne2 : r ≠ 2 := by
    intro h2
    obtain ⟨k, hk⟩ := ht_odd
    have : 2 ∣ t := h2 ▸ hr_dvd_t
    omega
  have hr_dvd_1qe : r ∣ 1 + q ^ n.factorization q := by
    rw [ht_eq]
    exact dvd_mul_of_dvd_right hr_dvd_t (1 + q)
  have hr_ne3 : r ≠ 3 := fun h3 => hnot3 (h3 ▸ hr_dvd_1qe)
  have hr_ne4 : r ≠ 4 := fun h4 => (by decide : ¬ Nat.Prime 4) (h4 ▸ hr_prime)
  have hr_ge5 : 5 ≤ r := by
    have hr_ge2 := hr_prime.two_le
    dsimp only [r] at hr_ne2 hr_ne3 hr_ne4 hr_ge2 ⊢
    omega
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have h1qe_dvd_2n : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← hbal]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq_pf
  have hr_dvd_n : r ∣ n :=
    ((hr_prime.odd_of_ne_two hr_ne2).coprime_two_right).dvd_of_dvd_mul_left
      (hr_dvd_1qe.trans h1qe_dvd_2n)
  have hr_pf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_n, hpos.ne'⟩
  have hmul_le : (1 + q) * r ≤ 1 + q ^ n.factorization q := by
    rw [ht_eq]
    exact Nat.mul_le_mul_left (1 + q) hr_le_t
  exact ⟨hq7, hnot3, r, hr_pf, hr_ge5, hmul_le, hr_dvd_1qe⟩

/-- Uniform bound on `q ≡ 2 (mod 3)` odd-exponent repeated prime factors in unitary perfect
numbers divisible by `9` (`2 ≤ n.factorization 3`), carrying the ternary-valuation cap. -/
def H1 : Prop :=
  ∃ D₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 3 →
    let O₂ := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 3 = 2 ∧
        (1 + q) ∣ 1 + q ^ n.factorization q ∧
        (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2)
    O₂.card ≤ n.factorization 3 →
    O₂.card ≤ D₁

/-- Uniform bound on `q ≡ 1 (mod 3)` odd-exponent repeated prime factors (`7 ≤ q`), each
coprime to `3` on `1 + q ^ e` and forcing a cofactor prime `r ≥ 5` of `n` with
`(1 + q) * r ≤ 1 + q ^ e`. -/
def H2 : Prop :=
  ∃ D₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let O₁ := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 7 ≤ q ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 3 = 1 ∧
        (1 + q) ∣ 1 + q ^ n.factorization q ∧
        (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2 ∧
        ¬ 3 ∣ 1 + q ^ n.factorization q)
    (∀ q ∈ O₁, ∃ r ∈ n.primeFactors, 5 ≤ r ∧
      (1 + q) * r ≤ 1 + q ^ n.factorization q ∧
      r ∣ 1 + q ^ n.factorization q) →
    O₁.card ≤ D₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨D₁, hD₁⟩ := h1
  obtain ⟨D₂, hD₂⟩ := h2
  refine ⟨max 1 D₁ + D₂ + 1, fun n hn => ?_⟩
  let O := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      (1 + q) ∣ 1 + q ^ n.factorization q ∧
      (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2)
  let O₂ := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 3 = 2 ∧
      (1 + q) ∣ 1 + q ^ n.factorization q ∧
      (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2)
  let O₁ := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 7 ≤ q ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧ q % 3 = 1 ∧
      (1 + q) ∣ 1 + q ^ n.factorization q ∧
      (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2 ∧
      ¬ 3 ∣ 1 + q ^ n.factorization q)
  have hsub : O ⊆ (O₂ ∪ O₁) ∪ {3} := by
    intro q hq
    obtain ⟨hq_pf, hq2, he3, hodd, hdvd, hv2⟩ := Finset.mem_filter.mp hq
    have hpr : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    simp only [Finset.mem_union, Finset.mem_singleton]
    rcases (show q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 by omega) with hm0 | hm1 | hm2
    · right
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp
        (Nat.dvd_of_mod_eq_zero hm0)).symm
    · left; right
      obtain ⟨hq7, hnot3, _⟩ :=
        exists_cofactor_prime_ge_five_of_one_mod_three hn hq_pf hq2 he3 hodd hm1
      exact Finset.mem_filter.mpr ⟨hq_pf, hq2, hq7, he3, hodd, hm1, hdvd, hv2, hnot3⟩
    · left; left
      exact Finset.mem_filter.mpr ⟨hq_pf, hq2, he3, hodd, hm2, hdvd, hv2⟩
  have hO₂_val : O₂.card ≤ n.factorization 3 := by
    refine (Finset.card_le_card (fun q hq => ?_)).trans (card_two_mod_three_le_val_three hn)
    obtain ⟨hq_pf, hq2, he3, hodd, hm2, _, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hq_pf, hq2, he3, hodd, hm2⟩
  have hb2 : O₂.card ≤ max 1 D₁ := by
    by_cases hv3 : 2 ≤ n.factorization 3
    · exact (hD₁ n hn hv3 hO₂_val).trans (le_max_right 1 D₁)
    · have hle1 : O₂.card ≤ 1 := by omega
      exact hle1.trans (le_max_left 1 D₁)
  have hO₁_cof : ∀ q ∈ O₁, ∃ r ∈ n.primeFactors, 5 ≤ r ∧
      (1 + q) * r ≤ 1 + q ^ n.factorization q ∧
      r ∣ 1 + q ^ n.factorization q := by
    intro q hq
    obtain ⟨hq_pf, hq2, _, he3, hodd, hm1, _, _, _⟩ := Finset.mem_filter.mp hq
    exact (exists_cofactor_prime_ge_five_of_one_mod_three hn hq_pf hq2 he3 hodd hm1).2.2
  have hb1 : O₁.card ≤ D₂ := hD₂ n hn hO₁_cof
  calc
    O.card ≤ ((O₂ ∪ O₁) ∪ {3}).card := Finset.card_le_card hsub
    _ ≤ (O₂ ∪ O₁).card + ({3} : Finset ℕ).card := Finset.card_union_le _ _
    _ ≤ (O₂.card + O₁.card) + 1 :=
        Nat.add_le_add (Finset.card_union_le O₂ O₁) (by simp)
    _ ≤ (max 1 D₁ + D₂) + 1 :=
        Nat.add_le_add (Nat.add_le_add hb2 hb1) le_rfl

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1
