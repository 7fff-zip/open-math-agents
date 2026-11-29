import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1
-- Credit: @rudyschnare-tech
--
-- Here v_3(n) = 128u with u odd, so 3^128 + 1 divides 1 + 3^v_3(n), a unitary factor of 2n.
-- (3^128+1)/2 = 257 * 275201 * 138424618868737 * 3913786281514524929 * 153849834853910661121,
-- so all five of these primes divide n (each division is checked numerically below).
-- The seed prime p carries no further information on its own: once 257 | n, p = 257 always
-- satisfies the existential. The step then splits on the parity of v_257(n):
--   H1: v_257(n) odd. Then 1 + 257 = 2 * 3 * 43 divides 1 + 257^v_257(n), so 43 | n.
--   H2: v_257(n) even, hence at least 2, so 257 is a repeated prime (257 ∈ S).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1

-- Case v_257(n) odd: 1 + 257 = 2 * 3 * 43 divides 1 + 257^v_257(n), a unitary factor of 2n, so 43 | n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    ((padicValNat 2 n % 6 = 3 ∧ 9 ∣ 2 ^ padicValNat 2 n + 1) ∨
      (padicValNat 2 n % 6 ≠ 3 ∧ ¬ 9 ∣ 2 ^ padicValNat 2 n + 1 ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 3 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1)) →
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 128 * u) →
    (∀ q ∈ ({257, 275201, 138424618868737, 3913786281514524929, 153849834853910661121} : Finset ℕ), q ∣ n) →
    Odd (n.factorization 257) → 43 ∣ n →
    padicValNat 2 n ≤ A

-- Case v_257(n) even, hence at least 2: 257 is a repeated prime, 257 ∈ S.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    ((padicValNat 2 n % 6 = 3 ∧ 9 ∣ 2 ^ padicValNat 2 n + 1) ∨
      (padicValNat 2 n % 6 ≠ 3 ∧ ¬ 9 ∣ 2 ^ padicValNat 2 n + 1 ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 3 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1)) →
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 128 * u) →
    (∀ q ∈ ({257, 275201, 138424618868737, 3913786281514524929, 153849834853910661121} : Finset ℕ), q ∣ n) →
    Even (n.factorization 257) → 257 ∈ S →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn S hS hcard h3S ht3 ht5 ht7 hz hmod hseed _hbridge
  obtain ⟨u, _p, hu, hv3, -, -, -, -, -, -, h257, -, -, -, -⟩ := hseed
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hprod
  have h3sq : 3 ^ 2 ∣ n := ((hS 3).mp h3S).2.2
  have h3n : 3 ∣ n := dvd_trans (dvd_pow_self 3 two_ne_zero) h3sq
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have hd3 : 1 + 3 ^ n.factorization 3 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h3mem
  have hbig : 3 ^ 128 + 1 ∣ 1 + 3 ^ n.factorization 3 := by
    have h := hu.nat_add_dvd_pow_add_pow (3 ^ 128) 1
    rw [one_pow, ← pow_mul] at h
    rw [hv3, add_comm 1 (3 ^ (128 * u))]
    exact h
  have hdiv : ∀ r : ℕ, r ∣ 3 ^ 128 + 1 → Nat.Coprime r 2 → r ∣ n := by
    intro r hr hc
    exact hc.dvd_of_dvd_mul_left (hr.trans (hbig.trans hd3))
  have hall : ∀ q ∈ ({257, 275201, 138424618868737, 3913786281514524929,
      153849834853910661121} : Finset ℕ), q ∣ n := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact hdiv _ (by norm_num) (by decide)
  have h257p : Nat.Prime 257 := by norm_num
  have h257mem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h257p, h257, hn0⟩
  have hd257 : 1 + 257 ^ n.factorization 257 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h257mem
  by_cases hodd : Odd (n.factorization 257)
  · have h1 : 1 + 257 ∣ 1 + 257 ^ n.factorization 257 := by
      have h := hodd.nat_add_dvd_pow_add_pow 1 257
      rwa [one_pow] at h
    have h43 : 43 ∣ n := (by decide : Nat.Coprime 43 2).dvd_of_dvd_mul_left
      ((show 43 ∣ 1 + 257 by norm_num).trans (h1.trans hd257))
    exact le_trans (hA1 n hn S hS hcard h3S ht3 ht5 ht7 hz hmod ⟨u, hu, hv3⟩ hall hodd h43)
      (le_max_left _ _)
  · have heven : Even (n.factorization 257) := Nat.not_odd_iff_even.mp hodd
    have hpos : 0 < n.factorization 257 := Nat.Prime.factorization_pos_of_dvd h257p hn0 h257
    have hf2 : 2 ≤ n.factorization 257 := by
      obtain ⟨k, hk⟩ := heven
      omega
    have hsq : 257 ^ 2 ∣ n := (Nat.Prime.pow_dvd_iff_le_factorization h257p hn0).mpr hf2
    have h257S : 257 ∈ S := (hS 257).mpr ⟨h257p, by norm_num, hsq⟩
    exact le_trans (hA2 n hn S hS hcard h3S ht3 ht5 ht7 hz hmod ⟨u, hu, hv3⟩ hall heven h257S)
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
