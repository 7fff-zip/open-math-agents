import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3
import Mathlib

/-!
# Seed and modulo-3 decomposition of simple-prime dyadic bands for Erdos Problem 1052

Reduces `OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3.H1` (uniform bound on the number of dyadic
intervals occupied by simple prime factors of a unitary perfect number) by:
1. Unconditionally eliminating all simple primes `p ≤ 29`, which occupy at most 5 dyadic bands.
2. Proving the unconditional 3-adic valuation bound `outside_res_two_simple_card_le_v3` showing
   that simple outside primes above 29 congruent to 2 mod 3 are bounded in count by `v_3(n)`.
3. Splitting the remaining large simple primes into three distinct arithmetic regimes:
   - `H1`: seed simple primes `p > 29` dividing `2 ^ v_2(n) + 1`,
   - `H2`: outside simple primes `p > 29` not dividing `2 ^ v_2(n) + 1` with `p % 3 = 1`,
   - `H3`: outside simple primes `p > 29` not dividing `2 ^ v_2(n) + 1` with `p % 3 = 2`.
-/

-- Credit: @JamesonII2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H1_R1

/-- Uniform dyadic-band bound for simple seed primes above 29 dividing `2 ^ v_2(n) + 1`. -/
def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ((n.primeFactors.filter (fun p =>
    n.factorization p = 1 ∧ 29 < p ∧ p ∣ 2 ^ n.factorization 2 + 1)).image Nat.log2).card ≤ K

/-- Uniform dyadic-band bound for simple outside primes above 29 congruent to 1 mod 3. -/
def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ((n.primeFactors.filter (fun p =>
    n.factorization p = 1 ∧ 29 < p ∧ ¬ p ∣ 2 ^ n.factorization 2 + 1 ∧ p % 3 = 1)).image Nat.log2).card ≤ K

/-- Uniform dyadic-band bound for simple outside primes above 29 congruent to 2 mod 3. -/
def H3 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ((n.primeFactors.filter (fun p =>
    n.factorization p = 1 ∧ 29 < p ∧ ¬ p ∣ 2 ^ n.factorization 2 + 1 ∧ p % 3 = 2)).image Nat.log2).card ≤ K

section

private lemma small_simple_bands_le_five (n : ℕ) :
    ((n.primeFactors.filter (fun p => n.factorization p = 1 ∧ p ≤ 29)).image Nat.log2).card ≤ 5 := by
  have hsub :
      (n.primeFactors.filter (fun p => n.factorization p = 1 ∧ p ≤ 29)).image Nat.log2 ⊆
        Finset.range 5 := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
    have hp' := Finset.mem_filter.mp hp
    have hle : p ≤ 29 := hp'.2.2
    have hp_ne : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp'.1).ne_zero
    have hlt : p.log2 < 5 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (((Nat.le_log2 hp_ne).mp (le_refl p.log2)).trans_lt (by omega : p < 2 ^ 5))
    exact Finset.mem_range.mpr hlt
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma prime_gt_29_mod_three {p : ℕ} (hp : p.Prime) (h29 : 29 < p) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  have hne : p % 3 ≠ 0 := by
    intro h0
    have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h3
    omega
  omega

/-- Every simple outside prime above 29 congruent to 2 mod 3 contributes at least 1 to `v_3(n)`. -/
theorem outside_res_two_simple_card_le_v3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p =>
      n.factorization p = 1 ∧ 29 < p ∧ ¬ p ∣ 2 ^ n.factorization 2 + 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 := by
  let x := fun p : ℕ => 1 + p ^ n.factorization p
  let S := n.primeFactors.filter (fun p =>
    n.factorization p = 1 ∧ 29 < p ∧ ¬ p ∣ 2 ^ n.factorization 2 + 1 ∧ p % 3 = 2)
  have hbal : (∑ p ∈ n.primeFactors, (x p).factorization 3) = n.factorization 3 := by
    rw [← Nat.factorization_prod_apply (fun p _ => by dsimp [x]; omega : ∀ p ∈ n.primeFactors, x p ≠ 0)]
    rw [show (∏ p ∈ n.primeFactors, x p) = 2 * n from OMA.R_Erdos1052_erdos_1052_R4.balance_eq h,
      Nat.factorization_mul (by decide) h.2.ne', Finsupp.add_apply, Nat.prime_two.factorization]
    simp
  have hsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have h1 : S.card ≤ ∑ p ∈ S, (x p).factorization 3 := by
    calc S.card = ∑ _p ∈ S, (1 : ℕ) := by simp
      _ ≤ ∑ p ∈ S, (x p).factorization 3 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have he : n.factorization p = 1 := hp'.2.1
        have hmod : p % 3 = 2 := hp'.2.2.2.2
        have hdvd : 3 ∣ x p := by
          dsimp [x]
          rw [he, pow_one]
          exact Nat.dvd_of_mod_eq_zero (by omega)
        exact (by decide : Nat.Prime 3).factorization_pos_of_dvd (by dsimp [x]; omega) hdvd
  have h2 : (∑ p ∈ S, (x p).factorization 3) ≤ ∑ p ∈ n.primeFactors, (x p).factorization 3 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  exact h1.trans (h2.trans_eq hbal)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3.H1 := by
  rintro ⟨K1, hK1⟩ ⟨K2, hK2⟩ ⟨K3, hK3⟩
  refine ⟨5 + K1 + K2 + K3, ?_⟩
  intro n hn
  let S := n.primeFactors.filter (fun p => n.factorization p = 1)
  let S0 := n.primeFactors.filter (fun p => n.factorization p = 1 ∧ p ≤ 29)
  let S1 := n.primeFactors.filter (fun p =>
    n.factorization p = 1 ∧ 29 < p ∧ p ∣ 2 ^ n.factorization 2 + 1)
  let S2 := n.primeFactors.filter (fun p =>
    n.factorization p = 1 ∧ 29 < p ∧ ¬ p ∣ 2 ^ n.factorization 2 + 1 ∧ p % 3 = 1)
  let S3 := n.primeFactors.filter (fun p =>
    n.factorization p = 1 ∧ 29 < p ∧ ¬ p ∣ 2 ^ n.factorization 2 + 1 ∧ p % 3 = 2)
  have hcov : S ⊆ S0 ∪ (S1 ∪ (S2 ∪ S3)) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpf : p ∈ n.primeFactors := hp'.1
    have he : n.factorization p = 1 := hp'.2
    by_cases hle : p ≤ 29
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpf, he, hle⟩)
    · have hgt : 29 < p := by omega
      by_cases hseed : p ∣ 2 ^ n.factorization 2 + 1
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpf, he, hgt, hseed⟩))
      · rcases prime_gt_29_mod_three (Nat.prime_of_mem_primeFactors hpf) hgt with hm1 | hm2
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpf, he, hgt, hseed, hm1⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpf, he, hgt, hseed, hm2⟩)))
  have himg : S.image Nat.log2 ⊆
      S0.image Nat.log2 ∪ (S1.image Nat.log2 ∪ (S2.image Nat.log2 ∪ S3.image Nat.log2)) := by
    rw [← Finset.image_union, ← Finset.image_union, ← Finset.image_union]
    exact Finset.image_subset_image hcov
  have hcard : (S.image Nat.log2).card ≤
      (S0.image Nat.log2).card + (S1.image Nat.log2).card +
      (S2.image Nat.log2).card + (S3.image Nat.log2).card := by
    have c0 := Finset.card_le_card himg
    have c1 := Finset.card_union_le (S0.image Nat.log2)
      (S1.image Nat.log2 ∪ (S2.image Nat.log2 ∪ S3.image Nat.log2))
    have c2 := Finset.card_union_le (S1.image Nat.log2)
      (S2.image Nat.log2 ∪ S3.image Nat.log2)
    have c3 := Finset.card_union_le (S2.image Nat.log2) (S3.image Nat.log2)
    omega
  have b0 : (S0.image Nat.log2).card ≤ 5 := small_simple_bands_le_five n
  have b1 : (S1.image Nat.log2).card ≤ K1 := hK1 n hn
  have b2 : (S2.image Nat.log2).card ≤ K2 := hK2 n hn
  have b3 : (S3.image Nat.log2).card ≤ K3 := hK3 n hn
  change (S.image Nat.log2).card ≤ 5 + K1 + K2 + K3
  omega

end

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H1_R1
