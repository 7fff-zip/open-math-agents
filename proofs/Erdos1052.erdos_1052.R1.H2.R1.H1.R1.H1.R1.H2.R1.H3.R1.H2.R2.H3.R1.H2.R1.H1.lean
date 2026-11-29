import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2.H3.R1.H2.R1.H1. Its hypothesis is defined in reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2.H3.R1.H2.R1.lean (already imported).
-- A step can only be proved: there is no disproof form.
--
-- 3 the only repeated odd prime of the unitary perfect number n, exponent 19, and a = padicValNat 2 n an odd
-- multiple of 524 (a mod 1048 = 524): there is no such n, so any bound works.
--
-- Hypotheses of the step that are used: n unitary perfect, 3 the only repeated odd prime, exponent of 3 equal
-- to 19, and a mod 1048 = 524. The others are not needed, and no two hypotheses are played against each other.
--
-- Argument (the forced-root method of the reduction, with a prime beyond its range 4.3 * 10^7). As a is an odd
-- multiple of 524, 2^524 + 1 divides 2^a + 1. The prime q = 1271332666556177 divides 2^524 + 1 (factor from
-- factordb.com, the divisibility is checked by the kernel), so q is a simple prime of n.
-- q + 1 = 2 * 3 * 499 * 424626809137, so 499 is a simple prime of n, and 499 + 1 = 2^2 * 5^3: the square 5^2
-- would divide n, but 3 is the only repeated odd prime. Contradiction.
--
-- q is certified prime by a chain of three Lucas certificates:
--   q - 1 = 2^4 * 7 * 131 * 86650263533 (primitive root 3),
--   86650263533 - 1 = 2^2 * 7 * 3094652269 (primitive root 2),
--   3094652269 - 1 = 2^2 * 3^2 * 85962563 (primitive root 2), and 85962563 is checked by norm_num.
--
-- Lemmas used from the import chain: facts, prime_dvd_prime_pow, kernel_balance_one (reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1) and two_pow_add_one_dvd_of_odd_mul (reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1). The derivation of the balance equation in OMA.solution follows the
-- lines of main of the reduction that defines this step, in the form used in the team's file
-- swarm/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- (class 568 for the exponent 13). binpow and the shape of the Lucas certificates are copied from the merged
-- reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H1.R3 (namespace
-- SeedExponent14, where binpow is private).

namespace S49c524

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

theorem binpow {p : ℕ} (g : ZMod (p+1)) (k : ℕ) :
    g ^ k = npowBinRecAuto k g := by
  change npowRecAuto k g = _
  rw [npowRec_eq_npowBinRec]

/-- All kernel evaluations of this file: the divisibility and the Lucas certificates. -/
theorem certs :
    (2 ^ 524 + 1) % 1271332666556177 = 0 ∧ Nat.Prime 1271332666556177 := by
  have h1 : Nat.Prime 3094652269 := by
    apply lucas_primality _ (2 : ZMod 3094652269)
    · rw [binpow]; decide +kernel
    · intro q hq hd
      rw [show 3094652269-1 = (2:ℕ)^2*3^2*85962563 by decide] at hd
      rcases hq.dvd_mul.mp hd with h|h
      · rcases hq.dvd_mul.mp h with h|h
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
          subst q; rw [binpow]; decide +kernel
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h)
          subst q; rw [binpow]; decide +kernel
      · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 85962563)).mp h
        subst q; rw [binpow]; decide +kernel
  have h2 : Nat.Prime 86650263533 := by
    apply lucas_primality _ (2 : ZMod 86650263533)
    · rw [binpow]; decide +kernel
    · intro q hq hd
      rw [show 86650263533-1 = (2:ℕ)^2*7*3094652269 by decide] at hd
      rcases hq.dvd_mul.mp hd with h|h
      · rcases hq.dvd_mul.mp h with h|h
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
          subst q; rw [binpow]; decide +kernel
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp h
          subst q; rw [binpow]; decide +kernel
      · have eq := (Nat.prime_dvd_prime_iff_eq hq h1).mp h
        subst q; rw [binpow]; decide +kernel
  have h3 : Nat.Prime 1271332666556177 := by
    apply lucas_primality _ (3 : ZMod 1271332666556177)
    · rw [binpow]; decide +kernel
    · intro q hq hd
      rw [show 1271332666556177-1 = (2:ℕ)^4*7*131*86650263533 by decide] at hd
      rcases hq.dvd_mul.mp hd with h|h
      · rcases hq.dvd_mul.mp h with h|h
        · rcases hq.dvd_mul.mp h with h|h
          · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
            subst q; rw [binpow]; decide +kernel
          · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp h
            subst q; rw [binpow]; decide +kernel
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 131)).mp h
          subst q; rw [binpow]; decide +kernel
      · have eq := (Nat.prime_dvd_prime_iff_eq hq h2).mp h
        subst q; rw [binpow]; decide +kernel
  exact ⟨by decide +kernel, h3⟩

/-- The class a = 524 mod 1048 is impossible for the exponent 19. -/
theorem kill {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p)
    (h : m % (2 * 524) = 524) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, -, -, -, S6, -, -⟩ := facts hP hK E
  have hd : 2 ^ 524 + 1 ∣ 2 ^ m + 1 := two_pow_add_one_dvd_of_odd_mul (d := 524) h
  have hq : 1271332666556177 ∣ 2 ^ 524 + 1 := Nat.dvd_of_mod_eq_zero certs.1
  have gq : 1271332666556177 ∈ P :=
    S2 1271332666556177 certs.2 (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have g499 : 499 ∈ P :=
    S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 1271332666556177 gq (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)

end S49c524

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hiff he _ _ _ hc
  intros
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he, ha] at E
  exact S49c524.kill hP E (by omega)
