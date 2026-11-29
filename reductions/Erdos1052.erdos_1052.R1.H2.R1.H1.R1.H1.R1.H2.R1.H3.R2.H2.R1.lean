import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2
import Mathlib.NumberTheory.Multiplicity

/-!
The core 3^19 forces a finite cluster of simple primes through the factors of
1 + 3^19 and the prime divisors of their successors. That cluster contributes
at least 23 powers of 2 to the numerator, including the core, and five powers
of 3. Hence a ≥ 22 and the seed 2^a + 1 contributes at most fourteen powers of
3. For odd a this bounds the 3-adic valuation of a by thirteen.

The existing residue sieve eliminates 2-adic valuations 1, 3, 4, 5 and 6 of a.
The remaining problems concern odd a with the 3-adic restriction, a ≡ 4 mod 8,
and a divisible by 128. The hypotheses use the balance directly on a finite
prime support. The parent reconstruction theorem supplies that support.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2_H2_R1

open Finset

-- uses note #226945
-- uses note #240668

/-- The two factors of 1 + 3^19 and their descending shifts force ten simple primes. -/
theorem forced_support {a : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime)
    (hbal : (2 ^ a + 1) * (1 + 3 ^ 19) * (∏ q ∈ S, (1 + q)) =
      (2 * (2 ^ a * 3 ^ 19)) * (∏ q ∈ S, q)) :
    ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ) ⊆ S := by
  have supply (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
      (hd : p ∣ (2 ^ a + 1) * (1 + 3 ^ 19) * (∏ q ∈ S, (1 + q))) : p ∈ S := by
    have htwo : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    have hthree : ¬ p ∣ 3 := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
    have hcore : ¬ p ∣ 2 * (2 ^ a * 3 ^ 19) := by
      simp only [hp.dvd_mul]
      exact fun h => h.elim htwo (fun h => h.elim
        (fun e => htwo (hp.dvd_of_dvd_pow e)) (fun e => hthree (hp.dvd_of_dvd_pow e)))
    rw [hbal] at hd
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp ((hp.dvd_mul.mp hd).resolve_left hcore)
    exact (Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp hpq ▸ hq
  have fromCore (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
      (hd : p ∣ 1 + 3 ^ 19) : p ∈ S :=
    supply p hp hp2 hp3 ((dvd_mul_of_dvd_right hd (2 ^ a + 1)).mul_right _)
  have fromShift (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
      (hq : q ∈ S) (hd : p ∣ 1 + q) : p ∈ S :=
    supply p hp hp2 hp3 ((hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hq)).mul_left _)
  have h2851 := fromCore 2851 (by norm_num) (by decide) (by decide) (by decide)
  have h101917 := fromCore 101917 (by norm_num) (by decide) (by decide) (by decide)
  have h23 := fromShift 23 2851 (by decide) (by decide) (by decide) h2851 (by decide)
  have h31 := fromShift 31 2851 (by decide) (by decide) (by decide) h2851 (by decide)
  have h131 := fromShift 131 101917 (by decide) (by decide) (by decide) h101917 (by decide)
  have h389 := fromShift 389 101917 (by norm_num) (by decide) (by decide) h101917 (by decide)
  have h11 := fromShift 11 131 (by decide) (by decide) (by decide) h131 (by decide)
  have h13 := fromShift 13 389 (by decide) (by decide) (by decide) h389 (by decide)
  have h5 := fromShift 5 389 (by decide) (by decide) (by decide) h389 (by decide)
  have h7 := fromShift 7 13 (by decide) (by decide) (by decide) h13 (by decide)
  intro p hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The forced shifts spend 23 powers of 2 including the core, and five powers of 3. -/
theorem valuation_budget {a : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 * (2 ^ a * 3 ^ 19))
    (hbal : (2 ^ a + 1) * (1 + 3 ^ 19) * (∏ q ∈ S, (1 + q)) =
      (2 * (2 ^ a * 3 ^ 19)) * (∏ q ∈ S, q)) :
    22 ≤ a ∧ ¬ 3 ^ 15 ∣ 2 ^ a + 1 := by
  let F : Finset ℕ := {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}
  have hF : F ⊆ S := forced_support (fun q hq => (hS q hq).1) hbal
  have hdiv : (∏ q ∈ F, (1 + q)) ∣ ∏ q ∈ S, (1 + q) :=
    Finset.prod_dvd_prod_of_subset F S _ hF
  have h2 : 2 ^ 21 ∣ ∏ q ∈ S, (1 + q) := (show 2 ^ 21 ∣ ∏ q ∈ F, (1 + q) by decide).trans hdiv
  have h3 : 3 ^ 5 ∣ ∏ q ∈ S, (1 + q) := (show 3 ^ 5 ∣ ∏ q ∈ F, (1 + q) by decide).trans hdiv
  have hc {p : ℕ} (hp : p.Prime) (hp0 : p ∣ 2 * (2 ^ a * 3 ^ 19)) :
      Nat.Coprime p (∏ q ∈ S, q) := by
    refine hp.coprime_iff_not_dvd.mpr (fun hd => ?_)
    obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
    have eq := (Nat.prime_dvd_prime_iff_eq hp (hS q hq).1).mp hdq
    exact (hS q hq).2 (eq ▸ hp0)
  constructor
  · have h22 : 2 ^ 2 ∣ 1 + 3 ^ (19 : ℕ) := by decide
    have hd : 2 ^ 23 ∣ (2 * (2 ^ a * 3 ^ 19)) * ∏ q ∈ S, q := by
      rw [← hbal, ← show (2 : ℕ) ^ 2 * 2 ^ 21 = 2 ^ 23 by decide]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right h22 _) h2
    have hcore : (2 ^ 23 : ℕ) ∣ 2 * (2 ^ a * 3 ^ 19) :=
      ((hc Nat.prime_two (dvd_mul_right _ _)).pow_left _).dvd_of_dvd_mul_right hd
    have hcop : Nat.Coprime (2 ^ 23) (3 ^ 19) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    have hpow : (2 ^ 23 : ℕ) ∣ 2 ^ (a + 1) := by
      apply hcop.dvd_of_dvd_mul_right
      simpa [pow_succ, mul_left_comm, mul_comm, mul_assoc] using hcore
    have hb := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hpow
    omega
  · intro hd
    have hpow : (3 ^ 20 : ℕ) ∣ (2 * (2 ^ a * 3 ^ 19)) * ∏ q ∈ S, q := by
      rw [← hbal, ← show (3 : ℕ) ^ 15 * 3 ^ 5 = 3 ^ 20 by decide]
      exact Nat.mul_dvd_mul (hd.mul_right _) h3
    have hcore : (3 ^ 20 : ℕ) ∣ 2 * (2 ^ a * 3 ^ 19) :=
      ((hc (by decide : Nat.Prime 3) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_pow_self 3 (by decide : 19 ≠ 0)) _) _)).pow_left _).dvd_of_dvd_mul_right hpow
    have hc2 : Nat.Coprime (3 ^ 20) (2 * 2 ^ a) := by
      have h : Nat.Coprime 3 2 := by decide
      exact (h.mul_right (h.pow_right _)).pow_left _
    have hn : (3 ^ 20 : ℕ) ∣ 3 ^ 19 := hc2.dvd_of_dvd_mul_left (by simpa [mul_assoc] using hcore)
    exact (by decide : ¬ (3 ^ 20 : ℕ) ∣ 3 ^ 19) hn

/-- For odd exponents, lifting the exponent transfers the remaining 3-adic budget to a. -/
theorem odd_exponent_budget {a : ℕ} (ha : Odd a) (hseed : ¬ 3 ^ 15 ∣ 2 ^ a + 1) :
    ¬ 3 ^ 14 ∣ a := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hval : padicValNat 3 (2 ^ a + 1) = 1 + padicValNat 3 a := by
    have h := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1)
      (by decide) (by decide) (by decide) ha
    simpa only [one_pow, show padicValNat 3 (2 + 1) = 1 from padicValNat_self] using h
  intro h
  apply hseed
  apply (padicValNat_dvd_iff_le (by positivity : 2 ^ a + 1 ≠ 0)).mpr
  have hbound := (padicValNat_dvd_iff_le ha.pos.ne').mp h
  omega

/-- Odd exponents with the remaining 3-adic budget. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 22 ≤ a → (∀ j : ℕ, a ≠ 2 ^ j) → Odd a → ¬ 3 ^ 14 ∣ a →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 8, 16} : Finset ℕ), a % (2 * d) ≠ d) →
    (∀ d ∈ ({5, 7, 9, 11, 13, 17, 19, 41, 44, 73, 89, 107, 113, 129, 137, 159, 173, 181, 193, 211,
        213, 227, 233, 236, 237, 239, 244, 251, 263, 268, 271, 283, 284, 293, 309, 311, 316, 327,
        331, 332, 337, 367, 373, 381, 397} : Finset ℕ),
      a % (2 * d) ≠ d) →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 * (2 ^ a * 3 ^ 19)) →
    (2 ^ a + 1) * (1 + 3 ^ 19) * (∏ q ∈ S, (1 + q)) =
      (2 * (2 ^ a * 3 ^ 19)) * (∏ q ∈ S, q) → a ≤ A

/-- Even exponents with exactly two factors of 2. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 22 ≤ a → (∀ j : ℕ, a ≠ 2 ^ j) → a % 8 = 4 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 8, 16} : Finset ℕ), a % (2 * d) ≠ d) →
    (∀ d ∈ ({5, 7, 9, 11, 13, 17, 19, 41, 44, 73, 89, 107, 113, 129, 137, 159, 173, 181, 193, 211,
        213, 227, 233, 236, 237, 239, 244, 251, 263, 268, 271, 283, 284, 293, 309, 311, 316, 327,
        331, 332, 337, 367, 373, 381, 397} : Finset ℕ),
      a % (2 * d) ≠ d) →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 * (2 ^ a * 3 ^ 19)) →
    (2 ^ a + 1) * (1 + 3 ^ 19) * (∏ q ∈ S, (1 + q)) =
      (2 * (2 ^ a * 3 ^ 19)) * (∏ q ∈ S, q) → a ≤ A

/-- Exponents with at least seven factors of 2. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 22 ≤ a → (∀ j : ℕ, a ≠ 2 ^ j) → 128 ∣ a →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 8, 16} : Finset ℕ), a % (2 * d) ≠ d) →
    (∀ d ∈ ({5, 7, 9, 11, 13, 17, 19, 41, 44, 73, 89, 107, 113, 129, 137, 159, 173, 181, 193, 211,
        213, 227, 233, 236, 237, 239, 244, 251, 263, 268, 271, 283, 284, 293, 309, 311, 316, 327,
        331, 332, 337, 367, 373, 381, 397} : Finset ℕ),
      a % (2 * d) ≠ d) →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 * (2 ^ a * 3 ^ 19)) →
    (2 ^ a + 1) * (1 + 3 ^ 19) * (∏ q ∈ S, (1 + q)) =
      (2 * (2 ^ a * 3 ^ 19)) * (∏ q ∈ S, q) → a ≤ A

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2.H2 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩ ⟨A₃, h₃⟩
  refine ⟨max A₁ (max A₂ A₃), ?_⟩
  intro a _ haPower hs₁ hs₂ hs₃
  dsimp only
  intro hbal
  obtain ⟨S, hS, hbalance⟩ :=
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2.exists_support_iff (u := (2 ^ a + 1) * (1 + 3 ^ 19))
      (b := 2 ^ a * 3 ^ 19) (by positivity)).mpr hbal
  have heligible (q : ℕ) (hq : q ∈ S) : q.Prime ∧ ¬ q ∣ 2 * (2 ^ a * 3 ^ 19) :=
    ⟨(hS q hq).1, (hS q hq).2.1⟩
  obtain ⟨haMin, ha3⟩ := valuation_budget heligible hbalance
  by_cases hodd : Odd a
  · exact (h₁ a haMin haPower hodd (odd_exponent_budget hodd ha3)
      hs₁ hs₂ hs₃ S heligible hbalance).trans (le_max_left _ _)
  by_cases hfour : a % 8 = 4
  · exact (h₂ a haMin haPower hfour hs₁ hs₂ hs₃ S heligible hbalance).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have hs2 := hs₂ 2 (by decide)
    have hs8 := hs₂ 8 (by decide)
    have hs16 := hs₂ 16 (by decide)
    have hs32 := hs₁ 32 (by decide)
    have hs64 := hs₁ 64 (by decide)
    have hEven := Nat.not_odd_iff.mp hodd
    have hhigh : 128 ∣ a := by omega
    exact (h₃ a haMin haPower hhigh hs₁ hs₂ hs₃ S heligible hbalance).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R2_H2_R1
