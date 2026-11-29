import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2

-- Reduction of the repeated-257 case of Erdős 1052. Credit: @bioneye.
-- The balance and propagation lemmas are from the imported reduction chain.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open scoped BigOperators

-- First remaining case: 1024 exactly divides the exponent in the 2-adic sense.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 2048 = 1024 →
    padicValNat 2 n % 16 = 8 → padicValNat 2 n ≤ A

-- Second remaining case: the exponent is a multiple of 2^19, with v2(e) ≠ 20.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 524288 = 0 →
    n.factorization 257 % 2097152 ≠ 1048576 →
    padicValNat 2 n % 16 = 8 → padicValNat 2 n ≤ A

lemma doubleMod {e d : ℕ} (pos : 0 < d) (divides : e % d = 0)
    (excluded : e % (2 * d) ≠ d) : e % (2 * d) = 0 := by
  have rem : e % (2 * d) % d = 0 :=
    (Nat.mod_mod_of_dvd e (show d ∣ 2 * d from ⟨2, Nat.mul_comm 2 d⟩)).trans divides
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero rem
  cases k with
  | zero => simpa using hk
  | succ k =>
    cases k with
    | zero => exact (excluded (by simpa using hk)).elim
    | succ k =>
      have lower : 2 * d ≤ d * k.succ.succ := by
        rw [Nat.mul_comm 2 d]
        exact Nat.mul_le_mul_left d (by omega)
      have upper := Nat.mod_lt e (show 0 < 2 * d by omega)
      rw [hk] at upper
      exact (not_lt_of_ge lower upper).elim

/-- An odd factor below the square of the smallest possible prime factor is prime.
Every odd prime factor of b^(2^t)+1 is congruent to 1 modulo 2^(t+1). -/
private theorem primeFromDyadicFactor {q b t : ℕ}
    (hq : 1 < q) (hodd : q % 2 = 1) (hsmall : q < (2^(t+1)+1)^2)
    (hd : q ∣ b^(2^t)+1) : q.Prime := by
  by_contra hn
  have hp := Nat.minFac_prime (by omega : q ≠ 1)
  have hpq := Nat.minFac_dvd q
  have hp2 : q.minFac ≠ 2 := by
    intro heq
    rw [heq] at hpq
    omega
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 (hpq.trans hd)
  have hkpos : k ≠ 0 := by
    intro hk0
    rw [hk0, zero_mul, zero_add] at hk
    exact hp.ne_one hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
  have lower : 2^(t+1)+1 ≤ q.minFac := by
    rw [hk, Nat.succ_mul]
    omega
  exact (not_lt_of_ge ((Nat.pow_le_pow_left lower 2).trans
    (Nat.minFac_sq_le_self (by omega) hn))) hsmall

-- Each seed is a prime factor of 1 + 257^d. It also divides 1 + 257^e
-- whenever e is an odd multiple of d. The imported balance transfers it to P.
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem exponentCases {e m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (div256 : e % 256 = 0) :
    (e % 2048 = 1024 ∨ e % 524288 = 0) ∧ e % 2097152 ≠ 1048576 := by
  obtain ⟨followPrime, _, uniqueSource, _, _, noSquare, seedPrime, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 257)) balance
  have force (p t : ℕ)
      (bounds : 1 < p ∧ p % 2 = 1 ∧ p < (2^(t+1)+1)^2 ∧ p ≠ 257)
      (cert : (1 : ZMod p) + 257^(2^t) = 0)
      (residue : e % (2 * 2^t) = 2^t) : p ∈ P := by
    obtain ⟨hp1, hodd, hsmall, hne⟩ := bounds
    have divisor : p ∣ 1 + 257^(2^t) := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast <;> exact cert
    have hp := primeFromDyadicFactor (b := 257) (t := t) hp1 hodd hsmall
      (by simpa [Nat.add_comm] using divisor)
    exact seedPrime p hp (by omega) (by simpa using hne)
      (divisor.trans (one_add_pow_dvd_of_odd_mul residue))

  have exclude256 (residue : e % 512 = 256) : False := by
    have mem25601 := force 25601 8 (by decide)
      (by reduce_mod_char) residue
    have mem17 := followPrime 17 (by norm_num) (by decide) (by decide)
      25601 mem25601 (by decide +kernel)
    exact noSquare 3 (by decide) (by decide) (by decide) 17 mem17 (by decide +kernel)

  have exclude512 (residue : e % 1024 = 512) : False := by
    have mem40961 := force 40961 9 (by decide)
      (by reduce_mod_char) residue
    have mem6827 := followPrime 6827 (by norm_num) (by decide) (by decide)
      40961 mem40961 (by decide +kernel)
    have same := uniqueSource 3 (by decide) (by decide) (by decide)
      40961 mem40961 6827 mem6827 (by decide +kernel) (by decide +kernel)
    exact (by decide : (40961 : ℕ) ≠ 6827) same

  have exclude2048 (residue : e % 4096 = 2048) : False := by
    have mem114689 := force 114689 11 (by decide)
      (by reduce_mod_char) residue
    have mem5 := followPrime 5 (by norm_num) (by decide) (by decide)
      114689 mem114689 (by decide +kernel)
    have same := uniqueSource 3 (by decide) (by decide) (by decide)
      114689 mem114689 5 mem5 (by decide +kernel) (by decide +kernel)
    exact (by decide : (114689 : ℕ) ≠ 5) same

  have exclude4096 (residue : e % 8192 = 4096) : False := by
    have mem319489 := force 319489 12 (by decide)
      (by reduce_mod_char) residue
    have mem5 := followPrime 5 (by norm_num) (by decide) (by decide)
      319489 mem319489 (by decide +kernel)
    have mem743 := followPrime 743 (by norm_num) (by decide) (by decide)
      319489 mem319489 (by decide +kernel)
    have same := uniqueSource 3 (by decide) (by decide) (by decide)
      5 mem5 743 mem743 (by decide +kernel) (by decide +kernel)
    exact (by decide : (5 : ℕ) ≠ 743) same

  have exclude8192 (residue : e % 16384 = 8192) : False := by
    have mem124665857 := force 124665857 13 (by decide)
      (by reduce_mod_char) residue
    exact noSquare 3 (by decide) (by decide) (by decide) 124665857 mem124665857 (by decide +kernel)

  have exclude16384 (residue : e % 32768 = 16384) : False := by
    have mem163841 := force 163841 14 (by decide)
      (by reduce_mod_char) residue
    have mem47 := followPrime 47 (by norm_num) (by decide) (by decide)
      163841 mem163841 (by decide +kernel)
    have same := uniqueSource 3 (by decide) (by decide) (by decide)
      163841 mem163841 47 mem47 (by decide +kernel) (by decide +kernel)
    exact (by decide : (163841 : ℕ) ≠ 47) same

  have exclude32768 (residue : e % 65536 = 32768) : False := by
    have mem11272193 := force 11272193 15 (by decide)
      (by reduce_mod_char) residue
    exact noSquare 3 (by decide) (by decide) (by decide) 11272193 mem11272193 (by decide +kernel)

  have exclude65536 (residue : e % 131072 = 65536) : False := by
    have mem786433 := force 786433 16 (by decide)
      (by reduce_mod_char) residue
    have mem35747 := followPrime 35747 (by norm_num) (by decide) (by decide)
      786433 mem786433 (by decide +kernel)
    exact noSquare 3 (by decide) (by decide) (by decide) 35747 mem35747 (by decide +kernel)

  have exclude131072 (residue : e % 262144 = 131072) : False := by
    have mem409993217 := force 409993217 17 (by decide)
      (by reduce_mod_char) residue
    exact noSquare 3 (by decide) (by decide) (by decide) 409993217 mem409993217 (by decide +kernel)

  have exclude262144 (residue : e % 524288 = 262144) : False := by
    have mem26214401 := force 26214401 18 (by decide)
      (by reduce_mod_char) residue
    have mem137 := followPrime 137 (by norm_num) (by decide) (by decide)
      26214401 mem26214401 (by decide +kernel)
    have same := uniqueSource 3 (by decide) (by decide) (by decide)
      26214401 mem26214401 137 mem137 (by decide +kernel) (by decide +kernel)
    exact (by decide : (26214401 : ℕ) ≠ 137) same

  have exclude1048576 (residue : e % 2097152 = 1048576) : False := by
    have mem715128833 := force 715128833 20 (by decide)
      (by reduce_mod_char) residue
    exact noSquare 7 (by decide) (by decide) (by decide) 715128833 mem715128833 (by decide +kernel)

  refine ⟨?_, exclude1048576⟩
  have div512 : e % 512 = 0 := doubleMod (by decide) div256 exclude256
  have div1024 : e % 1024 = 0 := doubleMod (by decide) div512 exclude512
  by_cases remaining : e % 2048 = 1024
  · exact Or.inl remaining
  have div2048 : e % 2048 = 0 := doubleMod (by decide) div1024 remaining
  have div4096 : e % 4096 = 0 := doubleMod (by decide) div2048 exclude2048
  have div8192 : e % 8192 = 0 := doubleMod (by decide) div4096 exclude4096
  have div16384 : e % 16384 = 0 := doubleMod (by decide) div8192 exclude8192
  have div32768 : e % 32768 = 0 := doubleMod (by decide) div16384 exclude16384
  have div65536 : e % 65536 = 0 := doubleMod (by decide) div32768 exclude32768
  have div131072 : e % 131072 = 0 := doubleMod (by decide) div65536 exclude65536
  have div262144 : e % 262144 = 0 := doubleMod (by decide) div131072 exclude131072
  have div524288 : e % 524288 = 0 := doubleMod (by decide) div262144 exclude262144
  exact Or.inr div524288

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2.H3 := by
  rintro ⟨A, boundA⟩ ⟨B, boundB⟩
  refine ⟨max A B, ?_⟩
  intro n perfect uniqueRepeated div256 residue2
  have prime257 : Nat.Prime 257 := by norm_num
  obtain ⟨divides, simple⟩ := simple_of_unique_repeated perfect.2.ne' uniqueRepeated
  have inFactors : 257 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime257, divides, perfect.2.ne'⟩
  obtain ⟨primes, balance⟩ := kernel_balance_one perfect inFactors (by decide) simple
  obtain ⟨casesExp, excluded⟩ := exponentCases primes balance div256
  rcases casesExp with low | high
  · exact (boundA n perfect uniqueRepeated low residue2).trans (le_max_left A B)
  · exact (boundB n perfect uniqueRepeated high excluded residue2).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R2_H3_R1

