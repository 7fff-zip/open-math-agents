import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2
-- Credit: @survexman

/-! Trace the squarefree chain one level above the unique exponent-one supplier p of 31.
Since 3 is supplied by 5 + 1 alone, p is 1 mod 3. Either p divides the seed 2 ^ a + 1
(then p is 1 mod 2 ^ 21), or p has total odd supply one and some other odd component
r ^ e of n satisfies p ∣ 1 + r ^ e. -/

open scoped BigOperators

open OMA.Erdos1052HighSeed (odd_supply seed_dyadic_dvd)
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect)

namespace HighSeedChainUp

theorem three_not_dvd_seed {a : ℕ} (h4 : 524288 ∣ a) : ¬ 3 ∣ 2 ^ a + 1 := by
  obtain ⟨m, rfl⟩ := h4
  have hm : 524288 * m = 2 * (262144 * m) := by ring
  rw [hm, pow_mul]
  have h : (2 ^ 2) ^ (262144 * m) % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  omega

theorem fac_eq_one {n r : ℕ} {S : Finset ℕ} (hn0 : n ≠ 0) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrn : r ∣ n) (hlt : r < 2626)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hfloor : ∀ p ∈ S, 2626 ≤ p) :
    n.factorization r = 1 := by
  have hnot : ¬ r ^ 2 ∣ n := by
    intro hd
    have := hfloor r ((hS r).mpr ⟨hr, hr2, hd⟩)
    omega
  have hle : ¬ 2 ≤ n.factorization r := fun h =>
    hnot ((hr.pow_dvd_iff_le_factorization hn0).mpr h)
  have hpos := hr.factorization_pos_of_dvd hn0 hrn
  omega

theorem mod_three_of_supply {n p : ℕ} (hn0 : n ≠ 0) (h5 : 5 ∣ n)
    (h5fac : n.factorization 5 = 1)
    (h3eq : (∑ r ∈ n.primeFactors.erase 2, (1 + r ^ n.factorization r).factorization 3) = 1)
    (hp : p ∈ n.primeFactors.erase 2) (hpp : p.Prime) (hlarge : 2100 ≤ p)
    (he : n.factorization p = 1) : p % 3 = 1 := by
  classical
  have h5mem : 5 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, hn0⟩⟩
  let f := fun r : ℕ => (1 + r ^ n.factorization r).factorization 3
  have hsplit : (∑ r ∈ (n.primeFactors.erase 2).erase 5, f r) + f 5 = 1 :=
    (Finset.sum_erase_add (n.primeFactors.erase 2) f h5mem).trans h3eq
  have hf5 : 0 < f 5 := by
    apply Nat.prime_three.factorization_pos_of_dvd (by positivity)
    rw [h5fac]
    norm_num
  have hpmem : p ∈ (n.primeFactors.erase 2).erase 5 :=
    Finset.mem_erase.mpr ⟨by omega, hp⟩
  have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hpmem
  have hnd : ¬ 3 ∣ 1 + p := by
    intro hd
    have hpos : 0 < f p := by
      apply Nat.prime_three.factorization_pos_of_dvd (by positivity)
      rw [he, pow_one]
      exact hd
    omega
  have hne : ¬ 3 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp hd
    omega
  omega

theorem not_self_supply {r : ℕ} (h2 : 2 ≤ r) (hd : r ∣ 1 + r) : False := by
  have h1 : r ∣ 1 := (Nat.dvd_add_left (dvd_refl r)).mp hd
  have := Nat.le_of_dvd Nat.one_pos h1
  omega

end HighSeedChainUp

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) →
    (∃ k t z : ℕ, 10 ≤ k ∧ Odd t ∧ padicValNat 2 n = 2 ^ k * t ∧ z ∈ S ∧
      z % 3 = 2 ∧ z ∣ Nat.fermatNumber k ∧ 2 ^ (k + 2) ∣ z - 1) →
    524288 ∣ padicValNat 2 n →
    (∃ w ∈ S, w ≤ 1077785 ∧ ¬ w ∣ 2 ^ padicValNat 2 n + 1 ∧
      (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization w) =
        n.factorization w) →
    padicValNat 2 n + 1 ≤
      (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1),
        (1 + p ^ n.factorization p).factorization 2) + padicValNat 2 n / 21 →
    (∀ q : ℕ, q = 31 ∨ q = 223 ∨ q = 607 →
      ∃ p ∈ n.primeFactors.erase 2, 2100 ≤ p ∧ n.factorization p = 1 ∧
        (1 + p).factorization q = 1 ∧
        ∀ r ∈ n.primeFactors.erase 2, r ≠ p → ¬ q ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors.erase 2, 2100 ≤ p ∧ n.factorization p = 1 ∧
      (1 + p).factorization 31 = 1 ∧ p % 3 = 1 ∧ p ∣ 2 ^ padicValNat 2 n + 1 ∧
      2097152 ∣ p - 1) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) →
    (∃ k t z : ℕ, 10 ≤ k ∧ Odd t ∧ padicValNat 2 n = 2 ^ k * t ∧ z ∈ S ∧
      z % 3 = 2 ∧ z ∣ Nat.fermatNumber k ∧ 2 ^ (k + 2) ∣ z - 1) →
    524288 ∣ padicValNat 2 n →
    (∃ w ∈ S, w ≤ 1077785 ∧ ¬ w ∣ 2 ^ padicValNat 2 n + 1 ∧
      (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization w) =
        n.factorization w) →
    padicValNat 2 n + 1 ≤
      (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1),
        (1 + p ^ n.factorization p).factorization 2) + padicValNat 2 n / 21 →
    (∀ q : ℕ, q = 31 ∨ q = 223 ∨ q = 607 →
      ∃ p ∈ n.primeFactors.erase 2, 2100 ≤ p ∧ n.factorization p = 1 ∧
        (1 + p).factorization q = 1 ∧
        ∀ r ∈ n.primeFactors.erase 2, r ≠ p → ¬ q ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors.erase 2, 2100 ≤ p ∧ n.factorization p = 1 ∧
      (1 + p).factorization 31 = 1 ∧ p % 3 = 1 ∧ ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧
      (∑ r ∈ n.primeFactors.erase 2, (1 + r ^ n.factorization r).factorization p) = 1 ∧
      ∃ r ∈ n.primeFactors.erase 2, r ≠ p ∧ p ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hsq S hS hsize hadm h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall
    h223 h607 ha48 hthick hc2 hc44 hfloor hmin h1024 hF hdepth hw hbudget hsup
  classical
  have hn0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have hn2 : 2 ∣ n := by
    by_contra h
    have he := Nat.factorization_eq_zero_of_not_dvd h
    rw [Nat.factorization_def _ Nat.prime_two] at he
    exact (ne_of_gt (lt_of_lt_of_le (by decide : 0 < 48) ha48)) he
  obtain ⟨p, hp, hlarge, he, hval, huniq⟩ := hsup 31 (Or.inl rfl)
  obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
  obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hpm
  have h3seed := HighSeedChainUp.three_not_dvd_seed hdepth
  have h3eq := odd_supply hn hn2 Nat.prime_three (by decide) h3seed
  rw [HighSeedChainUp.fac_eq_one hn0 Nat.prime_three (by decide) h3 (by decide) hS hfloor] at h3eq
  have h5fac := HighSeedChainUp.fac_eq_one hn0 Nat.prime_five (by decide) h5 (by decide) hS hfloor
  have hmod3 : p % 3 = 1 :=
    HighSeedChainUp.mod_three_of_supply hn0 h5 h5fac h3eq hp hpp hlarge he
  by_cases hseed : p ∣ 2 ^ padicValNat 2 n + 1
  · have hdy := seed_dyadic_dvd hpp hp2 (show 2 ≤ 19 by decide) (k := 19) hdepth hseed
    exact (h₁ n hn hsq S hS hadm h3 h5 h7 h19 hres h31 hsmall
      h223 h607 ha48 hthick hc2 hc44 hfloor hF hdepth hw hbudget hsup
      ⟨p, hp, hlarge, he, hval, hmod3, hseed, hdy⟩).trans (le_max_left _ _)
  · have heq := odd_supply hn hn2 hpp hp2 hseed
    rw [he] at heq
    have hsome : ∃ r ∈ n.primeFactors.erase 2, p ∣ 1 + r ^ n.factorization r := by
      by_contra! hnone
      simp [Finset.sum_eq_zero (fun r hr => Nat.factorization_eq_zero_of_not_dvd (hnone r hr))] at heq
    obtain ⟨r, hr, hrd⟩ := hsome
    have hrp : r ≠ p := by
      rintro rfl
      rw [he, pow_one] at hrd
      exact HighSeedChainUp.not_self_supply hpp.two_le hrd
    exact (h₂ n hn hsq S hS hadm h3 h5 h7 h19 hres h31 hsmall
      h223 h607 ha48 hthick hc2 hc44 hfloor hF hdepth hw hbudget hsup
      ⟨p, hp, hlarge, he, hval, hmod3, hseed, heq, r, hr, hrp, hrd⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
