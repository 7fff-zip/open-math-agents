import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R3.H1 := by
  intro c hc a S
  dsimp only
  intro _ha hSsub hS hbal
  have hS2 : ∀ p ∈ S, p ≠ 2 := by
    intro p hp
    have h3 : 3 ≤ p := (Finset.mem_Icc.mp (hSsub hp)).1
    omega
  have hpow_dvd : 2 ^ (∑ t ∈ S, (1 + t).factorization 2) ∣
      (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) * ∏ p ∈ S, (1 + p) := by
    have h1 : 2 ^ (∑ t ∈ S, (1 + t).factorization 2) = ∏ t ∈ S, 2 ^ (1 + t).factorization 2 :=
      (Finset.prod_pow_eq_pow_sum S (fun t => (1 + t).factorization 2) 2).symm
    rw [h1]
    have h2 : (∏ t ∈ S, 2 ^ (1 + t).factorization 2) ∣ ∏ t ∈ S, (1 + t) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun t _ => Nat.ordProj_dvd (1 + t) 2
    exact h2.trans (dvd_mul_left _ _)
  rw [hbal] at hpow_dvd
  have hrhs_eq : 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    rw [pow_succ']
    ring
  rw [hrhs_eq] at hpow_dvd
  have hnot2 : ¬ 2 ∣ c * ∏ p ∈ S, p := by
    intro h2
    rcases Nat.prime_two.dvd_mul.mp h2 with h2c | h2P
    · rcases hc with ⟨m, hm⟩; rcases h2c with ⟨r, hr⟩; omega
    · obtain ⟨p, hpS, h2p⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp h2P
      exact hS2 p hpS ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hpS).1).mp h2p).symm
  have hcop : Nat.Coprime (2 ^ (∑ t ∈ S, (1 + t).factorization 2)) (c * ∏ p ∈ S, p) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left _
  have h2dvd : 2 ^ (∑ t ∈ S, (1 + t).factorization 2) ∣ 2 ^ (a + 1) :=
    hcop.dvd_of_dvd_mul_right hpow_dvd
  have hsum_le : ∑ t ∈ S, (1 + t).factorization 2 ≤ a + 1 :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h2dvd
  have hcard_le : S.card ≤ ∑ t ∈ S, (1 + t).factorization 2 := by
    have h1 : ∀ t ∈ S, 1 ≤ (1 + t).factorization 2 := by
      intro t ht
      have hodd : Odd t := (hS t ht).1.odd_of_ne_two (hS2 t ht)
      rcases hodd with ⟨m, hm⟩
      have hdvd : 2 ∣ 1 + t := ⟨m + 1, by omega⟩
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hdvd
    calc S.card = ∑ _t ∈ S, 1 := by simp
      _ ≤ ∑ t ∈ S, (1 + t).factorization 2 := Finset.sum_le_sum h1
  exact ⟨hsum_le, hcard_le.trans hsum_le⟩
