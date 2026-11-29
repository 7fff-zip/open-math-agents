import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Supplier Saturation and Cunningham-Cofactor Split for Target H1 (R2)

For a single-prime-power odd core c >= 25 (c != 9), a prime p in S with p = 3 (mod 4),
and a supplier prime r in S with p < r, r = 1 (mod 4), and 2p | r + 1, set the odd
cofactor t = (r + 1) / (2p). Because p does not divide b = 2^a c and S is squarefree,
the p-adic valuation of the unitary-perfect equation is saturated at 1 by 1 + r alone.

This yields three independent statements:
1. H1 (unconditional structural theorem): proves Odd t, p-adic saturation
   (p does not divide 1 + 2^a, 1 + c, or t), exact cofactor divisibility
   t | c times prod over S without p and r, and the mod-12 classification when t = 1
   (either p = 3, or p = 7 mod 12 and r = 1 mod 12).
2. H2 (pure Cunningham link regime, t = 1, p != 3): uniform bound on v2(1 + p) when
   r + 1 = 2p, p = 7 (mod 12), r = 1 (mod 12), and p divides neither 1 + 2^a nor 1 + c.
3. H3 (composite supplier regime, t >= 3): uniform bound on v2(1 + p) when r + 1 = 2pt
   with odd cofactor t >= 3 dividing c times prod over S without p and r, coprime to p, and
   p dividing neither 1 + 2^a nor 1 + c.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2

open scoped BigOperators

/-- Unconditional supplier saturation, odd cofactor divisibility, and mod-12 link
classification for r = 1 (mod 4) suppliers of p = 3 (mod 4). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ p ∈ S, p % 4 = 3 →
        ∀ r ∈ S, p < r → r % 4 = 1 → 2 * p ∣ r + 1 →
          let t := (r + 1) / (2 * p)
          Odd t ∧ ¬ p ∣ (1 + 2 ^ a) ∧ ¬ p ∣ (1 + c) ∧ ¬ p ∣ t ∧
          t ∣ c * ∏ s ∈ (S.erase p).erase r, s ∧
          (t = 1 → p = 3 ∨ (p % 12 = 7 ∧ r % 12 = 1))

/-- Pure first-kind Cunningham link regime: r + 1 = 2p with p = 7 (mod 12), r = 1 (mod 12),
and p-adic saturation outside r. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    ∃ V₁ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      S.card + (1 + c).factorization 2 ≤ a + 1 →
      ∀ p ∈ S, p % 12 = 7 →
        2 ≤ (1 + p).factorization 2 →
        ¬ p ∣ (1 + 2 ^ a) → ¬ p ∣ (1 + c) →
        (1 + c).factorization 2 + (S.card - 1) + (1 + p).factorization 2 ≤ a + 1 →
        (∃ r ∈ S, p < r ∧ r % 12 = 1 ∧ r + 1 = 2 * p) →
        (1 + p).factorization 2 ≤ V₁

/-- Composite supplier regime: r + 1 = 2pt with odd cofactor t >= 3 coprime to p
dividing c times prod over S without p and r, and p-adic saturation outside r. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    ∃ V₂ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      S.card + (1 + c).factorization 2 ≤ a + 1 →
      ∀ p ∈ S, p % 4 = 3 →
        2 ≤ (1 + p).factorization 2 →
        ¬ p ∣ (1 + 2 ^ a) → ¬ p ∣ (1 + c) →
        (1 + c).factorization 2 + (S.card - 1) + (1 + p).factorization 2 ≤ a + 1 →
        (∃ r ∈ S, ∃ t : ℕ, p < r ∧ r % 4 = 1 ∧ 3 ≤ t ∧ Odd t ∧
          r + 1 = 2 * p * t ∧ ¬ p ∣ t ∧ t ∣ c * ∏ s ∈ (S.erase p).erase r, s) →
        (1 + p).factorization 2 ≤ V₂

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 c hc_odd hc_pow hc_card hc_ne9 hc25
  obtain ⟨V₁, hV₁⟩ := h2 c hc_odd hc_pow hc_card hc_ne9 hc25
  obtain ⟨V₂, hV₂⟩ := h3 c hc_odd hc_pow hc_card hc_ne9 hc25
  refine ⟨max 2 (max V₁ V₂), fun a S => ?_⟩
  dsimp only
  intro ha5 hS4 hSsub hSprime heq hbal p hp hp43 hp_v2 hbud ⟨r, hr, hpr, hr41, h2p⟩
  set t := (r + 1) / (2 * p)
  obtain ⟨ht_odd, hp_ndvd_2a, hp_ndvd_c, hp_ndvd_t, ht_dvd, ht_link⟩ :=
    h1 c hc_odd hc_pow hc_card hc_ne9 hc25 a S ha5 hS4 hSsub hSprime heq p hp hp43 r hr hpr hr41 h2p
  have hmul : 2 * p * t = r + 1 := Nat.mul_div_cancel' h2p
  by_cases ht1 : t = 1
  · rcases ht_link ht1 with rfl | ⟨hp12, hr12⟩
    · have hfour : (1 + 3).factorization 2 = 2 := by
        rw [show (1 + 3 : ℕ) = 2 ^ 2 by decide, Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_same]
      rw [hfour]
      exact le_max_left 2 (max V₁ V₂)
    · have hr_eq : r + 1 = 2 * p := by simpa [ht1] using hmul.symm
      have hle := hV₁ a S ha5 hS4 hSsub hSprime heq hbal p hp hp12 hp_v2
        hp_ndvd_2a hp_ndvd_c hbud ⟨r, hr, hpr, hr12, hr_eq⟩
      exact le_trans hle (le_trans (le_max_left V₁ V₂) (le_max_right 2 (max V₁ V₂)))
  · have ht3 : 3 ≤ t := by
      rcases ht_odd with ⟨m, hm⟩
      omega
    have hle := hV₂ a S ha5 hS4 hSsub hSprime heq hbal p hp hp43 hp_v2
      hp_ndvd_2a hp_ndvd_c hbud ⟨r, hr, t, hpr, hr41, ht3, ht_odd, hmul.symm, hp_ndvd_t, ht_dvd⟩
    exact le_trans hle (le_trans (le_max_right V₁ V₂) (le_max_right 2 (max V₁ V₂)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2
