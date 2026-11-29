import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R5

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (H4 fact_pos)

private theorem val_prod (T : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ T, f p ≠ 0) :
    padicValNat 2 (∏ p ∈ T, f p) = ∑ p ∈ T, padicValNat 2 (f p) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    have hT (q) (hq : q ∈ T) := hf q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Finset.sum_insert hp,
      padicValNat.mul (hf p (Finset.mem_insert_self p T)) (Finset.prod_ne_zero_iff.mpr hT), ih hT]

private theorem pow_mod_four (p e : ℕ) (hp : p % 2 = 1) :
    p ^ e % 4 = (if e % 2 = 0 then 1 else p % 4) := by
  have hs : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h <;> rw [h] <;> decide
  have hbase : (p ^ 2) ^ (e / 2) % 4 = 1 := by rw [Nat.pow_mod, hs, one_pow]; decide
  by_cases he : e % 2 = 0
  · rw [if_pos he, show e = 2 * (e / 2) by omega, pow_mul]
    exact hbase
  · rw [if_neg he, show e = 2 * (e / 2) + 1 by omega, pow_succ, pow_mul, Nat.mul_mod, hbase, one_mul, Nat.mod_mod]

/-- The odd 2-adic budget cannot be supplied by an even number of terms all of valuation one. -/
theorem exists_mod_twelve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ∣ n) (ha : padicValNat 2 n % 2 = 0)
    (hq : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hc : n.primeFactors.card % 2 = 1) :
    ∃ p ∈ n.primeFactors, p % 12 = 7 ∧ n.factorization p % 2 = 1 := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T := n.primeFactors.erase 2
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hbalance : f 2 * (∏ p ∈ T, f p) = 2 * n := by
    rw [show f 2 * (∏ p ∈ T, f p) = ∏ p ∈ n.primeFactors, f p from
      Finset.mul_prod_erase _ _ h2]
    exact prod_eq_two_mul hn
  have hf (p : ℕ) : f p ≠ 0 := by dsimp [f]; positivity
  have hv2 : padicValNat 2 (f 2) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by have := fact_pos h2; omega)
    have hm := Nat.mod_eq_zero_of_dvd hd
    change ¬ 2 ∣ 1 + 2 ^ n.factorization 2
    omega
  have hprod := congrArg (padicValNat 2) hbalance
  rw [padicValNat.mul (hf 2) (Finset.prod_ne_zero_iff.mpr fun p _ => hf p), hv2, zero_add,
    val_prod T f (fun p _ => hf p), padicValNat.mul (by decide) hn.2.ne', padicValNat_self] at hprod
  by_contra! hnone
  have hval (p : ℕ) (hp : p ∈ T) : padicValNat 2 (f p) = 1 := by
    have hp' := Finset.mem_of_mem_erase hp
    have hp2 := Finset.ne_of_mem_erase hp
    have hodd := (Nat.prime_of_mem_primeFactors hp').odd_of_ne_two hp2
    have heven : 2 ∣ f p := by
      rw [show f p = p ^ n.factorization p + 1 by dsimp [f]; omega, ← even_iff_two_dvd]
      exact hodd.pow.add_one
    have hn4 : ¬ 2 ^ 2 ∣ f p := by
      intro hd
      have hm : f p % 4 = 0 := Nat.mod_eq_zero_of_dvd hd
      have hpodd : p % 2 = 1 := by obtain ⟨k, hk⟩ := hodd; omega
      have hpow := pow_mod_four p (n.factorization p) hpodd
      have hpe : n.factorization p % 2 = 1 := by
        by_contra h
        rw [if_pos (by omega)] at hpow
        dsimp [f] at hm
        omega
      rw [if_neg (by omega)] at hpow
      have hp4 : p % 4 = 3 := by dsimp [f] at hm; omega
      have hp3ne : p % 3 ≠ 0 := fun h => h3 ((Nat.dvd_of_mod_eq_zero h).trans
        (Nat.dvd_of_mem_primeFactors hp'))
      have hp3ne' : p % 3 ≠ 2 := fun h => by have := hq p hp' h; omega
      exact hnone p hp' (by omega) hpe
    have hl := (padicValNat_dvd_iff_le (hf p)).mp (show 2 ^ 1 ∣ f p by simpa using heven)
    have hu : ¬ 2 ≤ padicValNat 2 (f p) := fun h => hn4 ((padicValNat_dvd_iff_le (hf p)).mpr h)
    omega
  rw [Finset.sum_congr rfl hval, Finset.sum_const, smul_eq_mul, mul_one] at hprod
  have hT : T.card = n.primeFactors.card - 1 := Finset.card_erase_of_mem h2
  omega

-- Branch with a simple prime congruent to 7 modulo 12.
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
  ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∃ p ∈ n.primeFactors, p % 12 = 7 ∧ n.factorization p = 1) → padicValNat 2 n ≤ A

-- Otherwise there is such a repeated prime at odd exponent at least three.
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
  ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (¬ ∃ p ∈ n.primeFactors, p % 12 = 7 ∧ n.factorization p = 1) →
    (∃ p ∈ S, p % 12 = 7 ∧ n.factorization p % 2 = 1 ∧ 3 ≤ n.factorization p) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.H4 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS hc hna h3 ha _ _ hq _ _ _ _ _ hcard
  by_cases hs : ∃ p ∈ n.primeFactors, p % 12 = 7 ∧ n.factorization p = 1
  · exact (hA n hn h3 S hS hc hna hs).trans (le_max_left _ _)
  · obtain ⟨p, hp, hp12, hpo⟩ := exists_mod_twelve hn h3 ha hq hcard
    have he : n.factorization p ≠ 1 := fun h => hs ⟨p, hp, hp12, h⟩
    have hp3 : 3 ≤ n.factorization p := by omega
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpS := (hS p).mpr ⟨hprime, by omega,
      (hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    exact (hB n hn h3 S hS hc hna hs ⟨p, hpS, hp12, hpo, hp3⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R5
