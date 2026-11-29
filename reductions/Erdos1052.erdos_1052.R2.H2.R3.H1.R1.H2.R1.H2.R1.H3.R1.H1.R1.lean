import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
A prime q at least 3 with odd part of 1 + q equal to 1 is a Mersenne number 2^k - 1, k ≥ 2.
That residue is 3 mod 8 only for q = 3, and 7 mod 8 for every larger one.
Each residue class of the counted set gets its own bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1

open scoped BigOperators Classical

private theorem mersenne_mod_eight {q : ℕ} (hq : 3 ≤ q) (hord : ordCompl[2] (1 + q) = 1) :
    q % 8 = 3 ∨ q % 8 = 7 := by
  have heq : 1 + q = 2 ^ (1 + q).factorization 2 := by
    have hmul : 2 ^ (1 + q).factorization 2 = 1 + q := by
      simpa [hord] using Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    exact hmul.symm
  set k := (1 + q).factorization 2
  have h4 : 4 ≤ 2 ^ k := by
    have : 4 ≤ 1 + q := by omega
    rwa [heq] at this
  have hk : 2 ≤ k := by
    by_contra hk
    have hk1 : k < 2 := by omega
    interval_cases k <;> simp at h4
  have hk2 : k = 2 ∨ 3 ≤ k := by omega
  rcases hk2 with hk2 | hk3
  · have hq4 : 1 + q = 4 := by
      rw [heq, hk2]
      norm_num
    have : q = 3 := by omega
    left
    omega
  · have h8 : 8 ∣ 2 ^ k := by
      have hd : 2 ^ 3 ∣ 2 ^ k := pow_dvd_pow 2 hk3
      rwa [show (2 : ℕ) ^ 3 = 8 by decide] at hd
    have hmod : (1 + q) % 8 = 0 := by
      rw [heq]
      exact Nat.mod_eq_zero_of_dvd h8
    right
    omega

private theorem card_le_sum {c a b k1 k2 : ℕ} (ha : a ≤ k1) (hb : b ≤ k2) (hc : c ≤ a + b) :
    c ≤ k1 + k2 := by
  omega

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ p ∈ S, (S.filter (fun q => q ∣ 1 + p ∧ ordCompl[2] (1 + q) = 1 ∧ q % 8 = 3)).card ≤ K
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ p ∈ S, (S.filter (fun q => q ∣ 1 + p ∧ ordCompl[2] (1 + q) = 1 ∧ q % 8 = 7)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨K1, k1⟩ := h1 c hc hpow
  obtain ⟨K2, k2⟩ := h2 c hc hpow
  refine ⟨K1 + K2, ?_⟩
  intro a S b u ha hcard hsub hprime heq p hp
  have hA := k1 a S ha hcard hsub hprime heq p hp
  have hB := k2 a S ha hcard hsub hprime heq p hp
  have hsubf :
      S.filter (fun q => q ∣ 1 + p ∧ ordCompl[2] (1 + q) = 1) ⊆
        S.filter (fun q => q ∣ 1 + p ∧ ordCompl[2] (1 + q) = 1 ∧ q % 8 = 3) ∪
          S.filter (fun q => q ∣ 1 + p ∧ ordCompl[2] (1 + q) = 1 ∧ q % 8 = 7) := by
    intro q hq
    obtain ⟨hqS, hdiv, hord⟩ := Finset.mem_filter.mp hq
    have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hsub hqS)).1
    rcases mersenne_mod_eight hq3 hord with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqS, hdiv, hord, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqS, hdiv, hord, h⟩)
  exact card_le_sum hA hB ((Finset.card_le_card hsubf).trans (Finset.card_union_le _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
