import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H3
-- Credit: @rudyschnare-tech
--
-- Split on the exact 2-power t of v_3(n):
--   H1: t = 8. Then v_3(n) = 256u with u odd, so 3^256 + 1 divides 1 + 3^v_3(n), a unitary
--       factor of 2n, and
--       (3^256+1)/2 = 12289 * 8972801 * 891206124520373602817 * P90,
--       P90 = 707275264749309881405141965802671548079179711820351316861777644606207216944972589404100097
--       (all four prime; the last three are the factors that are 2 mod 3 and 1025 mod 1536, so one
--       of them is the seed prime). All four divide n (each division is checked numerically below).
--   H2: t >= 9, the seed clause unchanged except 9 <= t.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1

-- Case t = 8: v_3(n) = 256u with u odd, and every prime of (3^256+1)/2 divides n.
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
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 256 * u) →
    (∀ q ∈ ({12289, 8972801, 891206124520373602817,
      707275264749309881405141965802671548079179711820351316861777644606207216944972589404100097} : Finset ℕ), q ∣ n) →
    padicValNat 2 n ≤ A

-- Case t >= 9: the seed clause with 9 <= t.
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
    (∃ t u p : ℕ, 9 ≤ t ∧ Odd u ∧ n.factorization 3 = 2 ^ t * u ∧ 256 ∣ n.factorization 3 ∧
      p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧ p % 1536 = 1025 ∧ 11777 ≤ p ∧
      p ∣ (3 ^ (2 ^ t) + 1) / 2 ∧ orderOf (3 : ZMod p) = 2 ^ (t + 1) ∧
      2 ^ (t + 1) ∣ p - 1 ∧ ¬ 2 ^ (t + 2) ∣ p - 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn S hS hcard h3S ht3 ht5 ht7 hz hmod hseed
  obtain ⟨t, u, p, ht8, hu, hv3, h256, hp, hpn, hp3, hp1536, hp11777, hpdvd, hord, hdvd,
    hndvd⟩ := hseed
  by_cases ht : t = 8
  · subst ht
    have hv3' : n.factorization 3 = 256 * u := by
      rw [hv3]
      norm_num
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
    have hbig : 3 ^ 256 + 1 ∣ 1 + 3 ^ n.factorization 3 := by
      have h := hu.nat_add_dvd_pow_add_pow (3 ^ 256) 1
      rw [one_pow, ← pow_mul] at h
      rw [hv3', add_comm 1 (3 ^ (256 * u))]
      exact h
    have hdiv : ∀ r : ℕ, r ∣ 3 ^ 256 + 1 → Nat.Coprime r 2 → r ∣ n := by
      intro r hr hc
      exact hc.dvd_of_dvd_mul_left (hr.trans (hbig.trans hd3))
    have hall : ∀ q ∈ ({12289, 8972801, 891206124520373602817,
      707275264749309881405141965802671548079179711820351316861777644606207216944972589404100097} : Finset ℕ), q ∣ n := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact hdiv _ (by norm_num) (by decide)
    exact le_trans (hA1 n hn S hS hcard h3S ht3 ht5 ht7 hz hmod ⟨u, hu, hv3'⟩ hall)
      (le_max_left _ _)
  · have ht9 : 9 ≤ t := by omega
    exact le_trans (hA2 n hn S hS hcard h3S ht3 ht5 ht7 hz hmod
      ⟨t, u, p, ht9, hu, hv3, h256, hp, hpn, hp3, hp1536, hp11777, hpdvd, hord, hdvd, hndvd⟩)
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
