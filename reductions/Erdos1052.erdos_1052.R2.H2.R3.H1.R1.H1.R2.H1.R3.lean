import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2
import Mathlib

/-!
# A seed prime of the support is a root: no feeder, coprime to the core sum

Target: step `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R2.H1`, the uniform bound on
primitive seed primes p in S (p divides 2^a + 1 simply, 2a divides p - 1, and p
divides no 2^d + 1 for a proper odd-index divisor d of a).

H1 (proved below as `h1_holds`, via `seed_root`). In the balance equation
(2^a + 1) * sigma(c) * prod (1 + q) = 2b * prod q, with sigma(c) the unitary
divisor sum of the core, a prime p of S occurs to exponent exactly one on the
right, since p does not divide 2b and the primes of S are distinct. A seed prime
p (p divides 2^a + 1) has already spent that one valuation in 2^a + 1. Hence
- p does not divide sigma(c),
- p divides no shift 1 + y with y in S: a seed prime has no feeder in S, so it
  is the root of its descending shift tree.

H2: the primitive seed count of the target, restricted to seed primes with these
two root properties. main discharges them with H1.
-/

-- Credit: @t1c1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R3

open scoped BigOperators Classical

/-- A seed prime of S does not divide the core unitary divisor sum and has no feeder in S. -/
def H1 : Prop :=
  ∀ a c : ℕ, ∀ S : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    0 < a → Odd c → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    ∀ p ∈ S, p ∣ 2 ^ a + 1 →
      ¬ p ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ∧ ∀ y ∈ S, ¬ p ∣ 1 + y

/-- The primitive seed count of the target, for seed primes that are roots of S. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ ¬ p ^ 2 ∣ 2 ^ a + 1 ∧ 2 * a ∣ p - 1 ∧
        (∀ d, d ∣ a → d < a → Odd (a / d) → ¬ p ∣ 2 ^ d + 1) ∧
        ¬ p ∣ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) ∧
        ∀ y ∈ S, ¬ p ∣ 1 + y)).card ≤ K

/-- A prime of S occurs exactly once in 2b * prod S: its square does not divide it. -/
theorem sq_not_dvd_rhs (a c : ℕ) (S : Finset ℕ) (ha : 0 < a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) (p : ℕ) (hpS : p ∈ S) :
    ¬ p * p ∣ (2 * (2 ^ a * c)) * ∏ q ∈ S, q := by
  have hp := (hS p hpS).1
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (hS 2 hpS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have hsplit : ∏ q ∈ S, q = p * ∏ q ∈ S.erase p, q :=
    (Finset.mul_prod_erase S (fun q => q) hpS).symm
  rw [hsplit]
  intro h
  have h1 : p * p ∣ p * (2 * (2 ^ a * c) * ∏ q ∈ S.erase p, q) := by
    rw [show p * (2 * (2 ^ a * c) * ∏ q ∈ S.erase p, q) =
      2 * (2 ^ a * c) * (p * ∏ q ∈ S.erase p, q) by ring]
    exact h
  have h' : p ∣ 2 * (2 ^ a * c) * ∏ q ∈ S.erase p, q :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp h1
  rcases hp.dvd_mul.mp h' with h2b | hrest
  · rcases hp.dvd_mul.mp h2b with h2 | hb
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    · exact (hS p hpS).2 hb
  · obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hrest
    have hqS := Finset.mem_of_mem_erase hq
    have hne := Finset.ne_of_mem_erase hq
    exact hne ((Nat.prime_dvd_prime_iff_eq hp (hS q hqS).1).mp hpq).symm

/-- A seed prime of S is coprime to the core sum and divides no shift of S. -/
theorem seed_root (a c : ℕ) (S : Finset ℕ) (ha : 0 < a) (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (p : ℕ) (hpS : p ∈ S) (hseed : p ∣ 2 ^ a + 1) :
    ¬ p ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ∧ ∀ y ∈ S, ¬ p ∣ 1 + y := by
  have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc
  have key : ¬ p * p ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
      ∏ q ∈ S, (1 + q) := by
    rw [← hu, hbal]
    exact sq_not_dvd_rhs a c S ha hS p hpS
  refine ⟨fun h => key (dvd_mul_of_dvd_left (mul_dvd_mul hseed h) _), fun y hyS h => ?_⟩
  have hyprod : 1 + y ∣ ∏ q ∈ S, (1 + q) := Finset.dvd_prod_of_mem (fun q => 1 + q) hyS
  apply key
  rw [mul_right_comm]
  exact dvd_mul_of_dvd_left (mul_dvd_mul hseed (h.trans hyprod)) _

theorem h1_holds : H1 := by
  intro a c S b u ha hc hS hbal p hpS hseed
  exact seed_root a c S ha hc hS hbal p hpS hseed

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨K, hK⟩ := h2 c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hpS hbal => ?_⟩
  refine (Finset.card_le_card ?_).trans (hK a S ha hS4 hSsub hpS hbal)
  intro p hp
  obtain ⟨hpS', hseed, hsq, hdiv, hprim⟩ := Finset.mem_filter.mp hp
  obtain ⟨hsig, hfeed⟩ := h1 a c S (by omega) hc hpS hbal p hpS' hseed
  exact Finset.mem_filter.mpr ⟨hpS', hseed, hsq, hdiv, hprim, hsig, hfeed⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R3
