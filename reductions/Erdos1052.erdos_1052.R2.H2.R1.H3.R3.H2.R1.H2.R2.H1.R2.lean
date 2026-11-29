import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2
import Mathlib

/-!
2-adic valuation split on the even exponent a for the Fermat-anchored Cunningham successor branch.

When the 2-adic valuation of 1 + p is at most 2, the bound holds immediately. Otherwise p mod 8 = 7,
and we separate the even exponent a into two cases:
1. a mod 4 = 2: the Fermat factor 2^(2^1) + 1 = 5 divides 2^a + 1, forcing 5 to divide c or lie in S,
   while the Cunningham cofactor (r + 1) / (2p) is odd.
2. 4 divides a: v2(a) is at least 2, forcing r mod 8 = 1 and a higher 2-adic congruence on the
   Cunningham cofactor (r + 1) / (2p) that yields (r + 1) / (2p) mod 4 = 3 and 6p <= r + 1.

The arithmetic core (Fermat-number divisibility plus 2-adic lift of the Cunningham cofactor) is
isolated as the self-contained theorem H1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H1_R2

theorem five_dvd_core_or_mem_S {c a : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (ha5 : 5 ≤ a)
    (hSprime : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * ∏ q ∈ S, q)
    (h5_dvd : 5 ∣ 2 ^ a + 1) :
    5 ∣ c ∨ 5 ∈ S := by
  have h5p : Nat.Prime 5 := by norm_num
  have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1.u_eq_mul_sigmaStar hc_odd ha5
  dsimp only at hu
  rw [hu] at heq
  have h5_lhs : 5 ∣ (1 + 2 ^ a) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
      ∏ q ∈ S, (1 + q) := by
    have h5_12a : 5 ∣ 1 + 2 ^ a := by rwa [add_comm]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5_12a _) _
  rw [heq] at h5_lhs
  rcases h5p.dvd_mul.mp h5_lhs with h5_2b | h5_prod
  · rcases h5p.dvd_mul.mp h5_2b with h5_2 | h5_b
    · omega
    · rcases h5p.dvd_mul.mp h5_b with h5_2a | h5_c
      · have h5_2' : 5 ∣ 2 := h5p.dvd_of_dvd_pow h5_2a
        omega
      · exact Or.inl h5_c
  · obtain ⟨q, hqS, h5q⟩ := (h5p.prime.dvd_finsetProd_iff id).mp h5_prod
    have hqp : q.Prime := (hSprime q hqS).1
    rcases (Nat.dvd_prime hqp).mp h5q with h1 | hq5
    · omega
    · exact Or.inr (hq5 ▸ hqS)

/-- Arithmetic 2-adic lift and Fermat-number divisibility for even-exponent Fermat-anchored
Cunningham successors. -/
def H1 : Prop :=
  ∀ a p r : ℕ, 5 ≤ a → Even a → p.Prime → r.Prime → p % 4 = 3 → r % 4 = 1 →
    2 * p ∣ r + 1 → 2 ^ (a.factorization 2 + 1) ∣ r - 1 →
    2 ^ (2 ^ (a.factorization 2)) + 1 ∣ 2 ^ a + 1 ∧
    Odd ((r + 1) / (2 * p)) ∧
    2 ^ min ((1 + p).factorization 2) (a.factorization 2) ∣ (r + 1) / (2 * p) + 1

/-- Branch a mod 4 = 2 with v2(1 + p) >= 3: 5 divides 2^a + 1, forcing 5 to divide c or belong
to S, with an odd Cunningham cofactor (r + 1) / (2p). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ V2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → a % 4 = 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
        (∑ q ∈ S, (1 + q).factorization 2) = a + 1 →
      (5 ∣ c ∨ 5 ∈ S) →
      ∀ p ∈ S, p % 4 = 3 → 3 ≤ (1 + p).factorization 2 →
        (∃ r ∈ S, p < r ∧ 2 * p ∣ r + 1 ∧ r ∣ 2 ^ a + 1 ∧
          r % 4 = 1 ∧ 4 ∣ r - 1 ∧ Odd ((r + 1) / (2 * p))) →
        (1 + p).factorization 2 ≤ V2

/-- Branch 4 divides a with v2(1 + p) >= 3: r mod 8 = 1, the Fermat number 2^(2^v2(a)) + 1 divides
2^a + 1, and the 2-adic lift forces (r + 1) / (2p) mod 4 = 3 and 6p <= r + 1. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ V3 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ∣ a → 2 ≤ a.factorization 2 →
      2 ^ (2 ^ (a.factorization 2)) + 1 ∣ 2 ^ a + 1 →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
        (∑ q ∈ S, (1 + q).factorization 2) = a + 1 →
      ∀ p ∈ S, p % 4 = 3 → 3 ≤ (1 + p).factorization 2 →
        (∃ r ∈ S, p < r ∧ 2 * p ∣ r + 1 ∧ r ∣ 2 ^ a + 1 ∧
          r % 8 = 1 ∧ 2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧
          6 * p ≤ r + 1 ∧
          2 ^ min ((1 + p).factorization 2) (a.factorization 2) ∣ (r + 1) / (2 * p) + 1) →
        (1 + p).factorization 2 ≤ V3

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2.H1 := by
  intro h1 h2 h3 c hc_odd hc_pow hc_card hc225
  obtain ⟨V2, hV2⟩ := h2 c hc_odd hc_pow hc_card hc225
  obtain ⟨V3, hV3⟩ := h3 c hc_odd hc_pow hc_card hc225
  refine ⟨max 2 (max V2 V3), fun a S => ?_⟩
  dsimp only
  intro ha5 ha_even hS4 hSsub hSprime heq hexact p hp hp43 _hp_fac2
    ⟨r, hrS, hpr_lt, h2p_dvd, hFermat, hr4, hr_ord⟩
  by_cases hle2 : (1 + p).factorization 2 ≤ 2
  · exact hle2.trans (le_max_left _ _)
  · have hp_fac3 : 3 ≤ (1 + p).factorization 2 := by omega
    have hpp : p.Prime := (hSprime p hp).1
    have hrp : r.Prime := (hSprime r hrS).1
    obtain ⟨hFerm_dvd, hm_odd, hm_lift⟩ :=
      h1 a p r ha5 ha_even hpp hrp hp43 hr4 h2p_dvd hr_ord
    have ha_mod4 : a % 4 = 0 ∨ a % 4 = 2 := by
      obtain ⟨k, hk⟩ := ha_even
      omega
    rcases ha_mod4 with ha0 | ha2
    · have ha4 : 4 ∣ a := Nat.dvd_of_mod_eq_zero ha0
      have ha_fac2 : 2 ≤ a.factorization 2 := by
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp
          (by show 4 ∣ a; exact ha4)
      have h8_dvd : 8 ∣ r - 1 := by
        have hpow : (2 : ℕ) ^ 3 ∣ 2 ^ (a.factorization 2 + 1) :=
          Nat.pow_dvd_pow 2 (by omega)
        exact hpow.trans hr_ord
      have hr8 : r % 8 = 1 := by
        have hr1 : 1 ≤ r := hrp.one_le
        omega
      have h4_lift : 4 ∣ (r + 1) / (2 * p) + 1 := by
        have hpow : (2 : ℕ) ^ 2 ∣ 2 ^ min ((1 + p).factorization 2) (a.factorization 2) :=
          Nat.pow_dvd_pow 2 (by omega)
        exact hpow.trans hm_lift
      have hm_ge3 : 3 ≤ (r + 1) / (2 * p) := by
        obtain ⟨t, ht⟩ := h4_lift
        have hpos : 0 < (r + 1) / (2 * p) := by
          obtain ⟨q, hq⟩ := h2p_dvd
          have h2p_pos : 0 < 2 * p := by have := hpp.pos; omega
          have hq_pos : 0 < q := by
            rcases Nat.eq_zero_or_pos q with rfl | hq0
            · omega
            · exact hq0
          rw [hq, Nat.mul_div_cancel_left q h2p_pos]
          exact hq_pos
        omega
      have h6p : 6 * p ≤ r + 1 := by
        have hmul : 2 * p * ((r + 1) / (2 * p)) = r + 1 := Nat.mul_div_cancel' h2p_dvd
        have hle : 2 * p * 3 ≤ 2 * p * ((r + 1) / (2 * p)) :=
          Nat.mul_le_mul_left (2 * p) hm_ge3
        omega
      exact (hV3 a S ha5 ha4 ha_fac2 hFerm_dvd hS4 hSsub hSprime heq hexact
        p hp hp43 hp_fac3 ⟨r, hrS, hpr_lt, h2p_dvd, hFermat, hr8, hr_ord, h6p, hm_lift⟩).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · have ha_fac2_eq1 : a.factorization 2 = 1 := by
        have hge1 : 1 ≤ a.factorization 2 := by
          exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp
            (by show 2 ∣ a; omega)
        have hlt2 : ¬ 2 ≤ a.factorization 2 := by
          intro h2le
          have h4a : 2 ^ 2 ∣ a :=
            (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h2le
          omega
        omega
      have h5_dvd : 5 ∣ 2 ^ a + 1 := by
        rw [ha_fac2_eq1] at hFerm_dvd
        simpa using hFerm_dvd
      have h5_or : 5 ∣ c ∨ 5 ∈ S :=
        five_dvd_core_or_mem_S hc_odd ha5 hSprime heq h5_dvd
      have h4_r : 4 ∣ r - 1 := by
        rw [ha_fac2_eq1] at hr_ord
        simpa using hr_ord
      exact (hV2 a S ha5 ha2 hS4 hSsub hSprime heq hexact h5_or
        p hp hp43 hp_fac3 ⟨r, hrS, hpr_lt, h2p_dvd, hFermat, hr4, h4_r, hm_odd⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H1_R2
