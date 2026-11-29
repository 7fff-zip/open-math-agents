import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1
import Mathlib

/-!
Parity decomposition and product-divisibility bounds for primitive Fermat-root primes in S.

For the subset T of primes p in S dividing 2^a + 1 with full multiplicative order 2a,
the self-contained theorem H1 supplies:
1. Product divisibility (prod p in T, p) divides 2^a + 1 and the exponential count bound
   (2a + 1)^(|T|) <= 2^a + 1.
2. For odd a: 3 divides 2^a + 1, 3 is excluded from T, and 3 times (2a + 1)^(|T|) <= 2^a + 1.
3. For even a: every p in T satisfies p mod 4 = 1 and v2(1 + p) = 1.

In the odd-exponent branch H3, main additionally deduces from the unitary perfect equation
that 3 divides c or belongs to S.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1

theorem three_dvd_core_or_mem_S {c a : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (ha5 : 5 ≤ a)
    (hSprime : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * ∏ q ∈ S, q)
    (h3_dvd : 3 ∣ 2 ^ a + 1) :
    3 ∣ c ∨ 3 ∈ S := by
  have h3p : Nat.Prime 3 := by norm_num
  have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1.u_eq_mul_sigmaStar hc_odd ha5
  dsimp only at hu
  rw [hu] at heq
  have h3_lhs : 3 ∣ (1 + 2 ^ a) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
      ∏ q ∈ S, (1 + q) := by
    have h3_12a : 3 ∣ 1 + 2 ^ a := by rwa [add_comm]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3_12a _) _
  rw [heq] at h3_lhs
  rcases h3p.dvd_mul.mp h3_lhs with h3_2b | h3_prod
  · rcases h3p.dvd_mul.mp h3_2b with h3_2 | h3_b
    · omega
    · rcases h3p.dvd_mul.mp h3_b with h3_2a | h3_c
      · have h3_2' : 3 ∣ 2 := h3p.dvd_of_dvd_pow h3_2a
        omega
      · exact Or.inl h3_c
  · obtain ⟨q, hqS, h3q⟩ := (h3p.prime.dvd_finsetProd_iff id).mp h3_prod
    have hqp : q.Prime := (hSprime q hqS).1
    rcases (Nat.dvd_prime hqp).mp h3q with h1 | hq3
    · omega
    · exact Or.inr (hq3 ▸ hqS)

/-- Arithmetic product-divisibility, counting, and parity properties of any finite set of
primitive Fermat-root primes dividing 2^a + 1. -/
def H1 : Prop :=
  ∀ a : ℕ, 5 ≤ a → ∀ T : Finset ℕ,
    (∀ p ∈ T, p.Prime ∧ p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
      2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p) →
    ((∏ p ∈ T, p) ∣ 2 ^ a + 1 ∧ (2 * a + 1) ^ T.card ≤ 2 ^ a + 1) ∧
    (Odd a → 3 ∣ 2 ^ a + 1 ∧ 3 ∉ T ∧ 3 * (2 * a + 1) ^ T.card ≤ 2 ^ a + 1) ∧
    (Even a → ∀ p ∈ T, p % 4 = 1 ∧ (1 + p).factorization 2 = 1)

/-- Even-exponent primitive Fermat-root branch: every primitive prime p in T satisfies
p mod 4 = 1 and v2(1 + p) = 1 alongside the exponential product bound. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let T := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
        2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      (∏ p ∈ T, p) ∣ 2 ^ a + 1 →
      (2 * a + 1) ^ T.card ≤ 2 ^ a + 1 →
      (∀ p ∈ T, p % 4 = 1 ∧ (1 + p).factorization 2 = 1) →
      T.card ≤ M2

/-- Odd-exponent primitive Fermat-root branch: 3 divides 2^a + 1, forcing 3 to divide c or belong
to S, while 3 is disjoint from T and sharpens the product bound by a factor of 3. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ M3 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let T := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
        2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      (3 ∣ c ∨ 3 ∈ S) →
      (∏ p ∈ T, p) ∣ 2 ^ a + 1 →
      3 ∉ T →
      3 * (2 * a + 1) ^ T.card ≤ 2 ^ a + 1 →
      T.card ≤ M3

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 c hc_odd hc_pow hc_card hc225
  obtain ⟨M2, hM2⟩ := h2 c hc_odd hc_pow hc_card hc225
  obtain ⟨M3, hM3⟩ := h3 c hc_odd hc_pow hc_card hc225
  refine ⟨max M2 M3, fun a S => ?_⟩
  dsimp only
  intro ha5 hS4 hSsub hSprime heq hcard
  set T := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
    2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p)
  have hT : ∀ p ∈ T, p.Prime ∧ p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
      2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p := by
    intro p hp
    obtain ⟨hpS, hd, hord, h2a, hge⟩ := Finset.mem_filter.mp hp
    exact ⟨(hSprime p hpS).1, hd, hord, h2a, hge⟩
  obtain ⟨⟨hProd, hPow⟩, hOddPart, hEvenPart⟩ := h1 a ha5 T hT
  rcases Nat.even_or_odd a with ha_even | ha_odd
  · have hEvenT := hEvenPart ha_even
    exact (hM2 a S ha5 ha_even hS4 hSsub hSprime heq hcard hProd hPow hEvenT).trans
      (le_max_left M2 M3)
  · obtain ⟨h3_dvd, h3_nmem, h3_pow⟩ := hOddPart ha_odd
    have h3_or : 3 ∣ c ∨ 3 ∈ S :=
      three_dvd_core_or_mem_S hc_odd ha5 hSprime heq h3_dvd
    exact (hM3 a S ha5 ha_odd hS4 hSsub hSprime heq hcard h3_or hProd h3_nmem h3_pow).trans
      (le_max_right M2 M3)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1
