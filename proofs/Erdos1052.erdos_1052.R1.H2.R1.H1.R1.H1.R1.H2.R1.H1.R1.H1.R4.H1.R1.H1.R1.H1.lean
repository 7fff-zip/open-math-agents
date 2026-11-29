import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality

/-! A chain from a prime factor of 2^{401} + 1 forces a repeated 5. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R4.H1.R1.H1.R1.H1
-- Credit: @barislabs
-- The prime factor is listed in the Cunningham Project's table 2+, row 401.

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMAProof.UnitaryPerfect401

private lemma prime_of_lucas_list (n g : ℕ) (f : List (ℕ × ℕ))
    (hf : n - 1 = (f.map fun x => x.1 ^ x.2).prod)
    (hunit : (g : ZMod n) ^ (n - 1) = 1)
    (hcert : ∀ x ∈ f, x.1.Prime ∧ (g : ZMod n) ^ ((n - 1) / x.1) ≠ 1) :
    n.Prime := by
  refine lucas_primality n (g : ZMod n) hunit ?_
  intro q hq hd
  rw [hf] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hxprime, hxpow⟩ := hcert x hx
  have he := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqr)
  rwa [he]

private theorem prime_18885983617 : Nat.Prime 18885983617 := by
  refine prime_of_lucas_list 18885983617 15
    [(2, 7), (3, 2), (401, 1), (40883, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 401 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 40883 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_124739 : Nat.Prime 124739 := by
  refine prime_of_lucas_list 124739 2
    [(2, 1), (47, 1), (1327, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 47 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 1327 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_304612639 : Nat.Prime 304612639 := by
  refine prime_of_lucas_list 304612639 7
    [(2, 1), (3, 1), (11, 1), (37, 1), (124739, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 11 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 37 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_124739, by reduce_mod_char; decide +kernel⟩

private lemma exclude_401 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (exponent : m % 802 = 401) : False := by
  have factors_of_three : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨successor, root, unique, _, _, _, _, _⟩ := facts hP factors_of_three balance
  have small_factor : (18885983617 : ℕ) ∣ 2 ^ (401 : ℕ) + 1 := by decide +kernel
  have seed : 18885983617 ∈ P :=
    root 18885983617 prime_18885983617 (by norm_num) (by simp)
      (small_factor.trans (two_pow_add_one_dvd_of_odd_mul (d := 401) exponent))
  have first_link : 304612639 ∈ P :=
    successor 304612639 prime_304612639 (by norm_num) (by simp) 18885983617 seed (by norm_num)
  have second_link : 40507 ∈ P :=
    successor 40507 (by norm_num) (by norm_num) (by simp) 304612639 first_link (by norm_num)
  have third_link : 19 ∈ P :=
    successor 19 (by norm_num) (by norm_num) (by simp) 40507 second_link (by norm_num)
  have collision := unique 5 (by norm_num) (by norm_num) (by simp)
    304612639 first_link 19 third_link (by norm_num) (by norm_num)
  exact (by norm_num : (304612639 : ℕ) ≠ 19) collision

end OMAProof.UnitaryPerfect401

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n perfect repeated exponent_three _ _ _ congruence _ _ _ _
  have nonzero : n ≠ 0 := perfect.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr not_two not_three
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd nonzero (Nat.dvd_of_mem_primeFactors hr)
    have not_repeated : ¬ 2 ≤ n.factorization r := fun h =>
      not_three ((repeated r).mp
        ⟨prime, not_two, (prime.pow_dvd_iff_le_factorization nonzero).mpr h⟩)
    omega
  have prime_three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), nonzero⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one perfect prime_three (by norm_num) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  exact (OMAProof.UnitaryPerfect401.exclude_401 hP balance congruence).elim
