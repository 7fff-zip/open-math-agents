import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1
-- Credit: @defvs

-- a mod 976 = 488 and a mod 848 = 424 make a an odd multiple of 25864 = 8 * 53 * 61 (and of 8, from a mod 16 = 8).
-- So 257 | 2^8 + 1 and 103457 | 2^25864 + 1 both divide 2^a + 1: both are simple primes of n.
-- Then 43 divides 257 + 1 and 103457 + 1, two different simple primes: impossible (unique supplier).
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hiff he b2 _ _ _ _ b5 _ _ b9 => ?_⟩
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
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨_, S2, S3, _, _, _, _, _⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK E
  rw [← ha] at b2 b5 b9
  have h8 : n.factorization 2 % (2 * 8) = 8 := by omega
  have h53 : 53 ∣ 2 * (n.factorization 2 / 976) + 1 :=
    Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 53 61)
      ⟨2 * (n.factorization 2 / 848) + 1, by omega⟩
  obtain ⟨t, ht⟩ := h53
  have h25864 : n.factorization 2 % (2 * 25864) = 25864 := by omega
  have d8 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul (d := 8) h8
  have d2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul (d := 25864) h25864
  rw [show (2:ℕ) ^ 25864 = (2 ^ 200) ^ 129 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at d2
  have g257 := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : (257:ℕ) ∣ 2 ^ 8 + 1).trans d8)
  have g103457 := S2 103457 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : (103457:ℕ) ∣ (2 ^ 200) ^ 129 * 2 ^ 64 + 1).trans d2)
  exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 103457 g103457
    (by norm_num) (by norm_num)) (by norm_num)
