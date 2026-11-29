import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3
import Mathlib

/-!
# A rough occupied shift is a squarefree product of support primes

Target: step `Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2`: for a cutoff D depending
only on the core, bound the occupied shifts p in S (some simple Mersenne prime
q > 3 of S divides 1 + p) whose odd part ordCompl[2] (1 + p) has least prime
factor above D.

H1 (proved below as `h1_holds`, via `rough_support`). Every odd prime l of
ordCompl[2] (1 + p), p in S, divides the right side 2b * prod S of the balance
equation, so l divides c or l is a prime of S. In the second case l occurs exactly
once on the right side (l does not divide 2b and the primes of S are distinct),
so l^2 does not divide 1 + p.

H2: the target count restricted to shifts whose odd part has every prime factor in
S, each to the first power. main takes the cutoff max D c: above c no prime of the
odd part can divide c, so H1 places every rough shift in the H2 set. Thus the
remaining count only concerns shifts 1 + p = 2^e * (product of distinct primes of S).
-/

-- Credit: @t1c1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R3

open scoped BigOperators Classical

/-- Each prime of the odd part of a shift of S divides c, or is a prime of S dividing the shift once. -/
def H1 : Prop :=
  ∀ a c : ℕ, ∀ S : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    0 < a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    ∀ p ∈ S, ∀ l : ℕ, l.Prime → l ∣ ordCompl[2] (1 + p) →
      l ∣ c ∨ (l ∈ S ∧ ¬ l ^ 2 ∣ 1 + p)

/-- The rough occupied shift count, for shifts whose odd part is a squarefree product of primes of S. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ D B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p =>
        (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).Nonempty ∧
        D < (ordCompl[2] (1 + p)).minFac ∧
        ∀ l : ℕ, l.Prime → l ∣ ordCompl[2] (1 + p) → l ∈ S ∧ ¬ l ^ 2 ∣ 1 + p)).card ≤ B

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

/-- The odd part of a shift of S is supported on c and on simple primes of S. -/
theorem rough_support (a c : ℕ) (S : Finset ℕ) (ha : 0 < a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (p : ℕ) (hpS : p ∈ S) (l : ℕ) (hl : l.Prime) (hld : l ∣ ordCompl[2] (1 + p)) :
    l ∣ c ∨ (l ∈ S ∧ ¬ l ^ 2 ∣ 1 + p) := by
  have h1p : l ∣ 1 + p := hld.trans (Nat.ordCompl_dvd _ _)
  have hl2 : l ≠ 2 := by
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hld
  have hyprod : 1 + p ∣ ∏ q ∈ S, (1 + q) := Finset.dvd_prod_of_mem (fun q => 1 + q) hpS
  have hL : l ∣ 2 * (2 ^ a * c) * ∏ q ∈ S, q := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right (h1p.trans hyprod) _
  rcases hl.dvd_mul.mp hL with h2b | hprod
  · left
    rcases hl.dvd_mul.mp h2b with h2 | hb
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h2) hl2
    · rcases hl.dvd_mul.mp hb with h2a | hc
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp
          (hl.dvd_of_dvd_pow h2a)) hl2
      · exact hc
  · right
    obtain ⟨q, hqS, hlq⟩ := (hl.prime.dvd_finsetProd_iff _).mp hprod
    have hlq' : l = q := (Nat.prime_dvd_prime_iff_eq hl (hS q hqS).1).mp hlq
    subst hlq'
    refine ⟨hqS, fun hsq => ?_⟩
    rw [pow_two] at hsq
    apply sq_not_dvd_rhs a c S ha hS l hqS
    rw [← hbal]
    exact dvd_mul_of_dvd_right (hsq.trans hyprod) _

theorem h1_holds : H1 := by
  intro a c S b u ha hS hbal p hpS l hl hld
  exact rough_support a c S ha hS hbal p hpS l hl hld

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨D, B, hB⟩ := h2 c hc hpow
  refine ⟨max D c, B, fun a S ha hS4 hSsub hpS hbal => ?_⟩
  refine (Finset.card_le_card ?_).trans (hB a S ha hS4 hSsub hpS hbal)
  intro p hp
  obtain ⟨hpS', hM, hD⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hpS', hM, lt_of_le_of_lt (le_max_left _ _) hD, ?_⟩
  intro l hl hld
  have hmin : (ordCompl[2] (1 + p)).minFac ≤ l := Nat.minFac_le_of_dvd hl.two_le hld
  rcases h1 a c S (by omega) hpS hbal p hpS' l hl hld with hlc | hgood
  · exfalso
    have hlec := Nat.le_of_dvd hc.pos hlc
    have hcm := le_max_right D c
    omega
  · exact hgood

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R3
