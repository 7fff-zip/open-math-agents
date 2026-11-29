import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1
-- uses note #298766

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R1.H2.R1.H2
-- Credit: @usjpin

/-!
Splits the step by the class of a = padicValNat 2 n modulo 16 and proves the classes
a = 10 and a = 14 (mod 16) impossible, with no hypothesis needed.

Proof idea (Aurifeuillean factorization plus the mod-3 structure of the simple primes;
the argument of note 298766). Write a = 4k + 2 and v = 2^k - 1. Then
  2^a + 1 = 4 (v+1)^4 + 1 = (2v^2 + 2v + 1) (2v^2 + 6v + 5).
Every odd prime divisor of 2^a + 1 is a simple prime of n (it is not 11, as 11 divides neither
factor: both are sums of two coprime squares and 11 = 3 mod 4). Since 5 divides 2^a + 1, the
prime 3 has the supplier 5, and by uniqueness of suppliers every simple prime c with 3 | c + 1,
i.e. c = 2 (mod 3), equals 5.
If a = 10 (mod 16) then k = 2 (mod 4), 2^k = 4 (mod 15) and the plus factor is 11 (mod 15):
it is 2 (mod 3), so it has a prime divisor c = 2 (mod 3), and c = 5, but the factor is
1 (mod 5). If a = 14 (mod 16) then k = 3 (mod 4), 2^k = 8 (mod 15) and the minus factor is
8 (mod 15): again 2 (mod 3) but 3 (mod 5). Both are contradictions.

H1: the class a = 2 (mod 16).  H2: the class a = 6 (mod 16).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts five_dvd_two_pow_add_one prime_dvd_prime_pow exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- The step in the class padicValNat 2 n = 2 (mod 16). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    64 ≤ padicValNat 2 n → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+11^n.factorization 11 → q%3=1) → (∀ k ∈ ({7,8,11,14,15,19,23,24,27,28} : Finset ℕ), n.factorization 11 % (2*2^k) ≠ 2^k) →
    (∀ d ∈ ({5,7,13,17,19,23,31,37,41,43,47,59,61,67,71,73,79} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 11 % 64 = 0 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → 127 ∣ n → 241 ∣ n → 967 ∣ n → ¬ 31 ∣ n → ¬ 43 ∣ n → ¬ 103 ∣ n →
    padicValNat 2 n % 16 = 2 → padicValNat 2 n ≤ A

/-- The step in the class padicValNat 2 n = 6 (mod 16). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    64 ≤ padicValNat 2 n → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+11^n.factorization 11 → q%3=1) → (∀ k ∈ ({7,8,11,14,15,19,23,24,27,28} : Finset ℕ), n.factorization 11 % (2*2^k) ≠ 2^k) →
    (∀ d ∈ ({5,7,13,17,19,23,31,37,41,43,47,59,61,67,71,73,79} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 11 % 64 = 0 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → 127 ∣ n → 241 ∣ n → 967 ∣ n → ¬ 31 ∣ n → ¬ 43 ∣ n → ¬ 103 ∣ n →
    padicValNat 2 n % 16 = 6 → padicValNat 2 n ≤ A

/-- The Aurifeuillean identity 4 u^4 + 1 = (2u^2 - 2u + 1)(2u^2 + 2u + 1), with u = v + 1. -/
theorem aurif_identity (v : ℕ) :
    4 * (v + 1) ^ 4 + 1 = (2 * v * v + 2 * v + 1) * (2 * v * v + 6 * v + 5) := by
  ring

theorem two_pow_four_mul_add_two (k : ℕ) : 2 ^ (4 * k + 2) = 4 * (2 ^ k) ^ 4 := by
  first
  | ring1
  | (rw [pow_add, mul_comm 4 k, pow_mul]; ring1)
  | (rw [← pow_mul, pow_add, mul_comm k 4]; ring1)

/-- The minus factor is never divisible by 11 (it is v^2 + (v+1)^2 and -1 is not a square mod 11). -/
theorem not_eleven_dvd_minus (v : ℕ) : ¬ 11 ∣ 2 * v * v + 2 * v + 1 := by
  intro h
  have h' : ((2 * v * v + 2 * v + 1 : ℕ) : ZMod 11) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact h
  push_cast at h'
  generalize (v : ZMod 11) = x at h'
  revert x; decide

/-- The plus factor is never divisible by 11 (it is (v+1)^2 + (v+2)^2). -/
theorem not_eleven_dvd_plus (v : ℕ) : ¬ 11 ∣ 2 * v * v + 6 * v + 5 := by
  intro h
  have h' : ((2 * v * v + 6 * v + 5 : ℕ) : ZMod 11) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact h
  push_cast at h'
  generalize (v : ZMod 11) = x at h'
  revert x; decide

theorem two_pow_mod_fifteen_two (k : ℕ) (hk : k % 4 = 2) : 2 ^ k % 15 = 4 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j + 2 := ⟨k / 4, by omega⟩
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem two_pow_mod_fifteen_three (k : ℕ) (hk : k % 4 = 3) : 2 ^ k % 15 = 8 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j + 3 := ⟨k / 4, by omega⟩
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem plus_mod_fifteen (v : ℕ) (hv : v % 15 = 3) : (2 * v * v + 6 * v + 5) % 15 = 11 := by
  obtain ⟨t, rfl⟩ : ∃ t, v = 15 * t + 3 := ⟨v / 15, by omega⟩
  have e : 2 * (15 * t + 3) * (15 * t + 3) + 6 * (15 * t + 3) + 5
      = 11 + 15 * (30 * t * t + 18 * t + 2) := by ring
  rw [e, Nat.add_mul_mod_self_left]

theorem minus_mod_fifteen (v : ℕ) (hv : v % 15 = 7) : (2 * v * v + 2 * v + 1) % 15 = 8 := by
  obtain ⟨t, rfl⟩ : ∃ t, v = 15 * t + 7 := ⟨v / 15, by omega⟩
  have e : 2 * (15 * t + 7) * (15 * t + 7) + 2 * (15 * t + 7) + 1
      = 8 + 15 * (30 * t * t + 30 * t + 7) := by ring
  rw [e, Nat.add_mul_mod_self_left]

/-- A factor F of 2^a + 1 with F = 2 (mod 3), 11 not dividing F and 5 not dividing F
contradicts the uniqueness of the supplier of 3. -/
theorem no_bad_factor {n F : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11)
    (hm : padicValNat 2 n % 4 = 2) (hF : F ∣ 2 ^ padicValNat 2 n + 1)
    (hF3 : F % 3 = 2) (hF11 : ¬ 11 ∣ F) (hF5 : ¬ 5 ∣ F) : False := by
  classical
  obtain ⟨h11n, hsimp⟩ := simple_of_unique_repeated hn.2.ne' hu
  have h11f : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, h11n, hn.2.ne'⟩
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  obtain ⟨hP, E⟩ := kernel_balance_one hn h11f (by decide) hsimp
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2 ^ n.factorization 2 + 1) * (1 + 11 ^ n.factorization 11) *
      ∏ p ∈ P, (p + 1) = 2 ^ (n.factorization 2 + 1) *
      11 ^ n.factorization 11 * ∏ p ∈ P, p at E
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK := prime_dvd_prime_pow (e := n.factorization 11) (z := 11) (by decide)
  obtain ⟨_, seed, uniq, _, _, _, _, _⟩ := facts hP hK E
  have h5P := seed 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one hm)
  obtain ⟨c, hc, hcF, hc3⟩ := exists_prime_mod3 F hF3
  have hc2 : c ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ padicValNat 2 n + 1 := hcF.trans hF
    have h2' : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    omega
  have hc11 : c ∉ ({11} : Finset ℕ) := by
    intro h
    rw [Finset.mem_singleton.mp h] at hcF
    exact hF11 hcF
  have hcP := seed c hc hc2 hc11 (hcF.trans hF)
  have hc5 : c = 5 := uniq 3 (by decide) (by decide) (by decide) c hcP 5 h5P
    (by omega) (by decide)
  rw [hc5] at hcF
  exact hF5 hcF

/-- The classes a = 10 and a = 14 (mod 16) of a = padicValNat 2 n are impossible. -/
theorem no_class_ten_fourteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11)
    (hm : padicValNat 2 n % 4 = 2)
    (h16 : padicValNat 2 n % 16 = 10 ∨ padicValNat 2 n % 16 = 14) : False := by
  obtain ⟨k, hk⟩ : ∃ k, padicValNat 2 n = 4 * k + 2 := ⟨padicValNat 2 n / 4, by omega⟩
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  obtain ⟨v, hv⟩ : ∃ v, 2 ^ k = v + 1 := ⟨2 ^ k - 1, by omega⟩
  have hfac : 2 ^ padicValNat 2 n + 1 = (2 * v * v + 2 * v + 1) * (2 * v * v + 6 * v + 5) := by
    rw [hk, two_pow_four_mul_add_two, hv, aurif_identity]
  rcases h16 with h16 | h16
  · have hk4 : k % 4 = 2 := by omega
    have h15 := two_pow_mod_fifteen_two k hk4
    have hv15 : v % 15 = 3 := by omega
    have hM := plus_mod_fifteen v hv15
    exact no_bad_factor hn hu hm (F := 2 * v * v + 6 * v + 5)
      (by rw [hfac]; exact dvd_mul_left _ _) (by omega) (not_eleven_dvd_plus v) (by omega)
  · have hk4 : k % 4 = 3 := by omega
    have h15 := two_pow_mod_fifteen_three k hk4
    have hv15 : v % 15 = 7 := by omega
    have hL := minus_mod_fifteen v hv15
    exact no_bad_factor hn hu hm (F := 2 * v * v + 2 * v + 1)
      (by rw [hfac]; exact dvd_mul_right _ _) (by omega) (not_eleven_dvd_minus v) (by omega)

/-- The four classes of a modulo 16 when a = 2 (mod 4) (kept out of main, so that omega
does not see the divisibility hypotheses of the step). -/
theorem mod_sixteen_cases {a : ℕ} (ha : a % 4 = 2) :
    a % 16 = 2 ∨ a % 16 = 6 ∨ a % 16 = 10 ∨ a % 16 = 14 := by
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hu h64 hm h20 h28 hq hk hd he h3 h5 h7 h13 h127 h241 h967 h31 h43 h103
  rcases mod_sixteen_cases hm with h | h | h | h
  · exact (hA n hn hu h64 hm h20 h28 hq hk hd he h3 h5 h7 h13 h127 h241 h967 h31 h43 h103 h).trans
      (le_max_left _ _)
  · exact (hB n hn hu h64 hm h20 h28 hq hk hd he h3 h5 h7 h13 h127 h241 h967 h31 h43 h103 h).trans
      (le_max_right _ _)
  · exact (no_class_ten_fourteen hn hu hm (Or.inl h)).elim
  · exact (no_class_ten_fourteen hn hu hm (Or.inr h)).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H2_R1
