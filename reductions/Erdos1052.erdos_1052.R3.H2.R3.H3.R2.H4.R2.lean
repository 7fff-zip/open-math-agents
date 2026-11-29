import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2

-- Reduction Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H4.R2 of step Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H4
-- Credit: @nnkostov

/-!
# 3-adic splitting, exact 2-adic conservation, and mod-12 structure for `Erdos1052.R3.H2.R3.H3.R2.H4`

We reduce `OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2.H4` by proving unconditionally:
1. Exact 2-adic balance identity (`two_adic_partition_eq`): under `1 ≤ n.factorization 2`, the
   weighted 2-adic count `A.card + ∑ p ∈ C, v_2(1 + p^e_p)` equals `n.factorization 2 + 1`.
   Thus bounding `A.card` and `∑ p ∈ C, v_2(1 + p^e_p)` reduces to bounding `n.factorization 2`.
2. Graham 3-adic bound (`graham_three_adic_bound`): the number of prime factors `p ∣ n` with
   `p ≡ 2 (mod 3)` and odd exponent `n.factorization p` is at most `n.factorization 3`.
3. Non-multiple-of-3 structure (`zero_three_adic_structure`): when `n.factorization 3 = 0`,
   every prime `p ≡ 2 (mod 3)` dividing `n` has even exponent (in particular `Even (v_2 n)`),
   and every prime in the heavy class `C` satisfies `p ≡ 7 (mod 12)`.

This splits `R3.H2.R3.H3.R2.H4` into the three 3-adic regimes `v_3(n) = 0` (`H1`),
`v_3(n) = 1` (`H2`), and `2 ≤ v_3(n)` (`H3`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R2

open scoped BigOperators

/-- Non-multiple-of-3 regime (`3 ∤ n`): uniform bound on `n.factorization 2` equipped with
`Even (n.factorization 2)`, even exponents at all primes `≡ 2 (mod 3)`, `p ≡ 7 (mod 12)` on the
heavy class `C`, exact 2-adic conservation, seed prime embedding, and cross-divisibility. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    1 ≤ n.factorization 2 →
    n.factorization 3 = 0 →
    Even (n.factorization 2) →
    (∀ p ∈ n.primeFactors, p % 3 = 2 → Even (n.factorization p)) →
    (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
      p % 12 = 7 ∧ Odd (n.factorization p)) →
    n.factorization 2 + 1 =
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card +
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
        (1 + p ^ n.factorization p).factorization 2 →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (∀ q ∈ n.primeFactors.erase 2,
      q ^ n.factorization q ∣
        (1 + 2 ^ n.factorization 2) *
          ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) →
    n.factorization 2 ≤ B

/-- Simple-3 regime (`3 ∥ n`): uniform bound on `n.factorization 2` equipped with Graham's bound
that at most one prime factor `p ≡ 2 (mod 3)` has odd exponent, exact 2-adic conservation, seed
prime embedding, and cross-divisibility. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    1 ≤ n.factorization 2 →
    n.factorization 3 = 1 →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ 1 →
    n.factorization 2 + 1 =
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card +
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
        (1 + p ^ n.factorization p).factorization 2 →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (∀ q ∈ n.primeFactors.erase 2,
      q ^ n.factorization q ∣
        (1 + 2 ^ n.factorization 2) *
          ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) →
    n.factorization 2 ≤ B

/-- Repeated-3 regime (`9 ∣ n`): uniform bound on `n.factorization 2` equipped with Graham's
3-adic count bound `≤ n.factorization 3`, exact 2-adic conservation, seed prime embedding, and
cross-divisibility. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    1 ≤ n.factorization 2 →
    2 ≤ n.factorization 3 →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 →
    n.factorization 2 + 1 =
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card +
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
        (1 + p ^ n.factorization p).factorization 2 →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (∀ q ∈ n.primeFactors.erase 2,
      q ^ n.factorization q ∣
        (1 + 2 ^ n.factorization 2) *
          ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) →
    n.factorization 2 ≤ B

section Helpers

private lemma mem_two_primeFactors {n : ℕ} (hn : 0 < n) (ha : 1 ≤ n.factorization 2) :
    2 ∈ n.primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn.ne'⟩
  have hpow : 2 ^ 1 ∣ 2 ^ n.factorization 2 := Nat.pow_dvd_pow 2 ha
  simpa using hpow.trans (Nat.ordProj_dvd n 2)

private lemma factorization_two_one_add_pow_eq_one {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hce : Even e ∨ p % 4 = 1) : (1 + p ^ e).factorization 2 = 1 := by
  have hp_odd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have hpe4 : p ^ e % 4 = 1 := by
    rcases hce with he | hp4
    · obtain ⟨k, hk⟩ := he
      have hsq : (p ^ 2) % 4 = 1 := by
        rw [Nat.pow_mod]
        have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases h4 with h | h <;> simp [h]
      have he2 : e = 2 * k := by omega
      rw [he2, pow_mul, Nat.pow_mod, hsq, one_pow]
      decide
    · rw [Nat.pow_mod, hp4, one_pow]
      decide
  have hmod4 : (1 + p ^ e) % 4 = 2 := by omega
  have hdvd2 : 2 ^ 1 ∣ 1 + p ^ e := by rw [pow_one]; omega
  have hndvd4 : ¬ 2 ^ 2 ∣ 1 + p ^ e := by omega
  have hpos : 1 + p ^ e ≠ 0 := by omega
  have hle : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos).mp hdvd2
  have hlt : ¬ 2 ≤ (1 + p ^ e).factorization 2 := fun h2 =>
    hndvd4 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos).mpr h2)
  omega

private lemma factorization_two_one_add_two_pow {a : ℕ} (ha : 1 ≤ a) :
    (1 + 2 ^ a).factorization 2 = 0 := by
  have h2dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hndvd : ¬ 2 ∣ 1 + 2 ^ a := by
    obtain ⟨t, ht⟩ := h2dvd
    rw [ht]
    omega
  exact Nat.factorization_eq_zero_of_not_dvd hndvd

private lemma two_adic_partition_eq {n : ℕ} (hn : 0 < n)
    (hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (ha : 1 ≤ n.factorization 2) :
    n.factorization 2 + 1 =
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card +
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
        (1 + p ^ n.factorization p).factorization 2 := by
  have hfac := congrArg (fun x => x.factorization 2) hbal
  have hprod_ne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
  rw [Nat.factorization_prod hprod_ne, Finsupp.finsetSum_apply] at hfac
  have hrhs : (2 * n).factorization 2 = 1 + n.factorization 2 := by
    rw [Nat.factorization_mul (by omega) hn.ne', Finsupp.coe_add, Pi.add_apply,
      Nat.prime_two.factorization_self]
  rw [hrhs] at hfac
  have h2mem : 2 ∈ n.primeFactors := mem_two_primeFactors hn ha
  rw [← Finset.add_sum_erase n.primeFactors
    (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem] at hfac
  rw [factorization_two_one_add_two_pow ha, zero_add] at hfac
  rw [← Finset.sum_filter_add_sum_filter_not (n.primeFactors.erase 2)
    (fun p => Even (n.factorization p) ∨ p % 4 = 1)] at hfac
  have hAeq : (n.primeFactors.erase 2).filter (fun p => Even (n.factorization p) ∨ p % 4 = 1) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have hCeq : (n.primeFactors.erase 2).filter (fun p => ¬ (Even (n.factorization p) ∨ p % 4 = 1)) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hAeq, hCeq] at hfac
  have hsumA : ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1)),
      (1 + p ^ n.factorization p).factorization 2 =
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1))).card := by
    trans ∑ _ ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ (Even (n.factorization p) ∨ p % 4 = 1)), 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hp_mem, hp2, hce⟩ := Finset.mem_filter.mp hp
      exact factorization_two_one_add_pow_eq_one (Nat.prime_of_mem_primeFactors hp_mem) hp2 hce
    · simp
  rw [hsumA] at hfac
  omega

private lemma two_pow_odd_mod_three : ∀ k : ℕ, 2 ^ (2 * k + 1) % 3 = 2
  | 0 => by decide
  | k + 1 => by
    have ih := two_pow_odd_mod_three k
    have hpow : 2 ^ (2 * (k + 1) + 1) = 2 ^ (2 * k + 1) * 4 := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      norm_num
    rw [hpow, Nat.mul_mod, ih]

private lemma three_dvd_one_add_pow_of_mod_three_eq_two_odd {p e : ℕ}
    (hp3 : p % 3 = 2) (he : Odd e) : 3 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have hpe3 : p ^ (2 * k + 1) % 3 = 2 := by
    rw [Nat.pow_mod, hp3, two_pow_odd_mod_three k]
  exact Nat.dvd_of_mod_eq_zero (by omega)

private lemma graham_three_adic_bound {n : ℕ} (hn : 0 < n)
    (hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 := by
  have hfac := congrArg (fun x => x.factorization 3) hbal
  have hprod_ne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
  rw [Nat.factorization_prod hprod_ne, Finsupp.finsetSum_apply] at hfac
  have h2fac3 : Nat.factorization 2 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hrhs : (2 * n).factorization 3 = n.factorization 3 := by
    rw [Nat.factorization_mul (by omega) hn.ne', Finsupp.coe_add, Pi.add_apply, h2fac3, zero_add]
  rw [hrhs] at hfac
  let T := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
  have hsub : T ⊆ n.primeFactors := Finset.filter_subset _ _
  have hcard : T.card ≤ ∑ p ∈ T, (1 + p ^ n.factorization p).factorization 3 := by
    trans ∑ _ ∈ T, 1
    · simp
    · refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨_, hp3, hodd⟩ := Finset.mem_filter.mp hp
      have h3dvd : 3 ∣ 1 + p ^ n.factorization p :=
        three_dvd_one_add_pow_of_mod_three_eq_two_odd hp3 hodd
      exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by omega)).mp h3dvd
  have hle : ∑ p ∈ T, (1 + p ^ n.factorization p).factorization 3 ≤
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 :=
    Finset.sum_le_sum_of_subset hsub
  exact hcard.trans (hle.trans hfac.le)

private lemma zero_three_adic_structure {n : ℕ} (hn : 0 < n)
    (hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (ha : 1 ≤ n.factorization 2) (hv3 : n.factorization 3 = 0) :
    Even (n.factorization 2) ∧
      (∀ p ∈ n.primeFactors, p % 3 = 2 → Even (n.factorization p)) ∧
      (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ (Even (n.factorization p) ∨ p % 4 = 1)),
        p % 12 = 7 ∧ Odd (n.factorization p)) := by
  have h3b := graham_three_adic_bound hn hbal
  rw [hv3] at h3b
  have hTempty :
      n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p)) = ∅ :=
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h3b)
  have heven_mod2 : ∀ p ∈ n.primeFactors, p % 3 = 2 → Even (n.factorization p) := by
    intro p hp hp3
    rw [← Nat.not_odd_iff_even]
    intro hodd
    have hmem : p ∈ n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q)) :=
      Finset.mem_filter.mpr ⟨hp, hp3, hodd⟩
    rw [hTempty] at hmem
    exact Finset.notMem_empty p hmem
  have heven2 : Even (n.factorization 2) :=
    heven_mod2 2 (mem_two_primeFactors hn ha) (by decide)
  refine ⟨heven2, heven_mod2, ?_⟩
  intro p hp
  obtain ⟨hp_mem, hp2, hnot⟩ := Finset.mem_filter.mp hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_neven : ¬ Even (n.factorization p) := fun he => hnot (Or.inl he)
  have hodd : Odd (n.factorization p) := Nat.not_even_iff_odd.mp hp_neven
  have hp4_ne : p % 4 ≠ 1 := fun h1 => hnot (Or.inr h1)
  have hp_mod2 : p % 2 = 1 := (hp_prime.eq_two_or_odd).resolve_left hp2
  have hp4 : p % 4 = 3 := by omega
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_ne3 : p ≠ 3 := by
    rintro rfl
    have : 1 ≤ n.factorization 3 :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three hn.ne').mp hp_dvd
    omega
  have hp3_ne0 : p % 3 ≠ 0 := by
    intro h0
    exact hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_prime).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  have hp3_ne2 : p % 3 ≠ 2 := fun h2 => hp_neven (heven_mod2 p hp_mem h2)
  have hp12 : p % 12 = 7 := by omega
  exact ⟨hp12, hodd⟩

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2.H4 := by
  intro h1 h2 h3
  obtain ⟨B1, hB1⟩ := h1
  obtain ⟨B2, hB2⟩ := h2
  obtain ⟨B3, hB3⟩ := h3
  refine ⟨max (max B1 B2) B3 + 1, fun n hn hbal ha _ hseed hcross => ?_⟩
  have h2eq := two_adic_partition_eq hn hbal ha
  have h3b := graham_three_adic_bound hn hbal
  have hv2_le : n.factorization 2 ≤ max (max B1 B2) B3 := by
    by_cases hv30 : n.factorization 3 = 0
    · obtain ⟨heven2, heven_mod2, hmod12⟩ := zero_three_adic_structure hn hbal ha hv30
      have := hB1 n hn hbal ha hv30 heven2 heven_mod2 hmod12 h2eq hseed hcross
      exact this.trans (le_trans (le_max_left B1 B2) (le_max_left _ B3))
    · by_cases hv31 : n.factorization 3 = 1
      · have h3le1 : (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ 1 := by
          omega
        have := hB2 n hn hbal ha hv31 h3le1 h2eq hseed hcross
        exact this.trans (le_trans (le_max_right B1 B2) (le_max_left _ B3))
      · have hv32 : 2 ≤ n.factorization 3 := by omega
        have := hB3 n hn hbal ha hv32 h3b h2eq hseed hcross
        exact this.trans (le_max_right _ B3)
  constructor <;> omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R2
