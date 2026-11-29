import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H4.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H4
-- Credit: @ReSparkOS
--
-- The step is an open core: 3 is the only repeated odd prime of the unitary perfect number n,
-- a = padicValNat 2 n = 8 mod 16, and a avoids the classes excluded by the parent files.
-- Writing a = 8m with m odd, every prime factor k of m gives the class a mod 16k = 8k, in which
-- 2^(8k) + 1 divides 2^a + 1.
--
-- This reduction splits off the classes k = 251, 149, 61 (a an odd multiple of 2008, 1192, 488).
-- Each is stated for EVERY exponent of 3, because its obstruction uses only prime factors of 2^(8k) + 1
-- (taken from factordb.com and re-verified), not the exponent of 3:
--   H(k = 251): forced primes 577 <- 1153 <- 6917 <- 373517 <- 1494067 <- 143430431 <- P42 (prime factor of 2^2008 + 1); contradiction: 17 ^ 2 divides 577 + 1.
--   H(k = 149): forced primes 4911038083507045127173 <- 127686990171183173306497 <- 255373980342366346612993 (prime factor of 2^1192 + 1); contradiction: 29 ^ 2 divides 4911038083507045127173 + 1.
--   H(k = 61): forced primes 43 <- 257 (prime factor of 2^488 + 1); P48 <- P49 (prime factor of 2^488 + 1); contradiction: 11 divides both 43 + 1 and P48 + 1.
-- H4 is the remaining open core: the step with these k added to its list of excluded classes.
-- Proving H1, ..., H4 proves the step (case split below).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R2

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 2008 mod 4016. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 4016 = 2008 → padicValNat 2 n ≤ A

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 1192 mod 2384. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 2384 = 1192 → padicValNat 2 n ≤ A

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 488 mod 976. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 976 = 488 → padicValNat 2 n ≤ A

/-- The remaining core: the parent step with the classes k = 251, 149, 61 excluded as well. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 11 → padicValNat 2 n % 16 = 8 → 262 ≤ padicValNat 2 n → (∀ d,1 ≤ d → d ≤ 400 → d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) → padicValNat 2 n % 944 ≠ 472 → (∀ k ∈ ({101,113,131,163,191,389,827,953,1019,1163,1319,1453,1789,1871,2003,2207,2347,2381,2473,2621,2677,2753,2791,2801,3023,3181,3187,3517,3763,3797,3947,4051,4073,4133,4331,4481,4637,4679,4733,4969} ∪ {6379,6389,6431,6469,6473,6481,6557,6569,6607,6653,6689,6691,6701,6733,6761,6791,6793,6823,6829,6833,6841,6869,6871,6883,6911,6971,6991,7001,7013,7019,7043,7057,7069,7121,7177,7321,7333,7367,7411,7537} ∪ {7577,7583,7589,7607,7639,7717,7789,7793,7823,7841,7873,7883,7949,7951,7963,8003,8009,8011,8039,8093,8123,8171,8219,8269,8291,8429,8461,8543,8563,8581,8597,8599,8609,8623,8641,8663,8689,8707,8783,8821} ∪ {8851,8861,8867,8929,8933,8951,8969,9013,9017,9029,9043,9049,9109,9127,9133,9137,9199,9221,9227,9241,9257,9283,9293,9371,9377,9397,9419,9437,9467,9479,9497,9551,9587,9593,9623,9679,9689,9719,9739,9787} ∪ {9817,9901,9929,10033,10061,10079,10103,10111,10139,10141,10163,10211,10253,10267,10273,10303,10313,10333,10337,10391,10433,10453,10459,10529,10541,10589,10597,10631,10651,10853,10883,10889,10909,10937,10939,10981,11027,11069,11087,11117} ∪ {11149,11243} ∪ {71,73,83} ∪ {79,127,137} ∪ {251,149,61} : Finset ℕ), padicValNat 2 n % (16 * k) ≠ 8 * k) → padicValNat 2 n % 48 = 40 → padicValNat 2 n % 848 ≠ 424 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1.H4 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨A1 + A2 + A3 + A4, fun n x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => ?_⟩
  by_cases c1 : padicValNat 2 n % 4016 = 2008
  · have := h1 n x0 x1 c1
    omega
  by_cases c2 : padicValNat 2 n % 2384 = 1192
  · have := h2 n x0 x1 c2
    omega
  by_cases c3 : padicValNat 2 n % 976 = 488
  · have := h3 n x0 x1 c3
    omega
  have := h4 n x0 x1 x2 x3 x4 x5 x6 (fun k hk' => ?_) x8 x9
  · omega
  rcases Finset.mem_union.mp hk' with hold | hnew
  · exact x7 k hold
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hnew
    rcases hnew with rfl | rfl | rfl <;> omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R2
