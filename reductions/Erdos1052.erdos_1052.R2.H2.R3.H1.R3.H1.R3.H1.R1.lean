import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3

/-!
Residue mod 3 and exponent parity reduction for primitive Zsigmondy seed roots.

Any primitive Zsigmondy seed root r satisfies 2 * a divides r - 1 with 5 <= a, so r >= 11
and therefore r is not divisible by 3. Hence either r mod 3 = 2 or r mod 3 = 1.
H1 isolates the r mod 3 = 2 case, which is provable unconditionally via 3-adic valuation
in the unitary balance equation (at most max 1 (v3 c) primes in S can satisfy 3 divides 1 + r).
H2 and H3 split the remaining r mod 3 = 1 primitive Zsigmondy seed roots by parity of a.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun r => r ∣ 2 ^ a + 1 ∧ r % 3 = 2)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      Odd a →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      (S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization r = 1 ∧
        (∀ p ∈ S, ¬ r ∣ 1 + p) ∧
        orderOf (2 : ZMod r) = 2 * a ∧ 2 * a ∣ r - 1 ∧ (∀ d < a, ¬ r ∣ 2 ^ d + 1) ∧
        r % 3 = 1 ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)).card ≤ K

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      Even a →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      (S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization r = 1 ∧
        (∀ p ∈ S, ¬ r ∣ 1 + p) ∧
        orderOf (2 : ZMod r) = 2 * a ∧ 2 * a ∣ r - 1 ∧ (∀ d < a, ¬ r ∣ 2 ^ d + 1) ∧
        r % 3 = 1 ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3.H1 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨K1, hK1⟩ := h1 c hc hpow
  obtain ⟨K2, hK2⟩ := h2 c hc hpow
  obtain ⟨K3, hK3⟩ := h3 c hc hpow
  refine ⟨K1 + max K2 K3, ?_⟩
  intro a S b u ha hS4 hSsub hpS hbal reaches
  let A := S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization r = 1 ∧
    (∀ p ∈ S, ¬ r ∣ 1 + p) ∧
    orderOf (2 : ZMod r) = 2 * a ∧ 2 * a ∣ r - 1 ∧ (∀ d < a, ¬ r ∣ 2 ^ d + 1) ∧
    ∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)
  let B1 := S.filter (fun r => r ∣ 2 ^ a + 1 ∧ r % 3 = 2)
  let B2 := S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization r = 1 ∧
    (∀ p ∈ S, ¬ r ∣ 1 + p) ∧
    orderOf (2 : ZMod r) = 2 * a ∧ 2 * a ∣ r - 1 ∧ (∀ d < a, ¬ r ∣ 2 ^ d + 1) ∧
    r % 3 = 1 ∧
    ∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)
  have hcover : A ⊆ B1 ∪ B2 := by
    intro r hrA
    obtain ⟨hrS, hrseed, hv1, hnotsh, hord, h2a, hmin, hqex⟩ := Finset.mem_filter.mp hrA
    have hrp := (hpS r hrS).1
    have hr3 : 3 ≤ r := (Finset.mem_Icc.mp (hSsub hrS)).1
    have hrm1_pos : 0 < r - 1 := by omega
    have hr11 : 11 ≤ r := by
      have hle := Nat.le_of_dvd hrm1_pos h2a
      omega
    have hr_ne3 : r ≠ 3 := by omega
    have hnot3 : ¬ 3 ∣ r := fun hd =>
      hr_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).mp hd).symm
    have hmod : r % 3 = 1 ∨ r % 3 = 2 := by
      have : r % 3 ≠ 0 := fun hz => hnot3 (Nat.dvd_of_mod_eq_zero hz)
      omega
    rcases hmod with hm1 | hm2
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hrS, hrseed, hv1, hnotsh, hord, h2a, hmin, hm1, hqex⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrS, hrseed, hm2⟩)
  have hc1 : B1.card ≤ K1 := hK1 a S ha hS4 hSsub hpS hbal
  have hc2 : B2.card ≤ max K2 K3 := by
    rcases Nat.even_or_odd a with he | ho
    · exact (hK3 a S ha hS4 hSsub hpS hbal he).trans (le_max_right _ _)
    · exact (hK2 a S ha hS4 hSsub hpS hbal ho).trans (le_max_left _ _)
  calc A.card ≤ (B1 ∪ B2).card := Finset.card_le_card hcover
    _ ≤ B1.card + B2.card := Finset.card_union_le B1 B2
    _ ≤ K1 + max K2 K3 := Nat.add_le_add hc1 hc2

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R1
