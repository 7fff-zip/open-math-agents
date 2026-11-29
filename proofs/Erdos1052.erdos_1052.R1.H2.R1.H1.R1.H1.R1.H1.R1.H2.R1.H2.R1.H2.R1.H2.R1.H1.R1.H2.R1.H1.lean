import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- uses note #317265
-- uses note #317385
-- The two residue hypotheses give smaller prime certificates for the
-- two-supplier argument in @sarrazola's proof at 9b147f94424c.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hOnlyThree _ _ _ _ h808 _ _ h664 _
  exfalso
  let a := padicValNat 2 n
  have h808' : a ≡ 33532 [MOD 808] := h808
  have h664' : a ≡ 33532 [MOD 664] := h664
  have hResidue : a % 67064 = 33532 := Nat.mod_lcm h808' h664'
  have hSmall : 11953 ∣ 2 ^ a + 1 := by
    simpa only [Nat.add_comm] using
      (by decide +kernel : 11953 ∣ 1 + 2 ^ 332).trans
        (one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 332) h664)
  have hLarge : 134129 ∣ 2 ^ a + 1 := by
    simpa only [Nat.add_comm] using
      (by decide +kernel : 134129 ∣ 1 + 2 ^ 33532).trans
        (one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 33532) hResidue)
  have d3 : 3 ∣ n :=
    (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hOnlyThree 3).mpr rfl).2.2
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, d3, hn.2.ne'⟩
  have hSimple (p : ℕ) (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
      n.factorization p = 1 := by
    have hPrime := Nat.prime_of_mem_primeFactors hp
    have hPos := hPrime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_contra h
    have hSquare := (hPrime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega : 2 ≤ _)
    exact hp3 ((hOnlyThree p).mp ⟨hPrime, hp2, hSquare⟩)
  obtain ⟨hPrimes, hBalance⟩ := kernel_balance_one hn h3 (by decide) hSimple
  rw [Nat.factorization_def n Nat.prime_two] at hBalance
  have hCore (p : ℕ) (hp : p.Prime) (hd : p ∣ 3 ^ n.factorization 3) :
      p ∈ ({3} : Finset ℕ) :=
    Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hd))
  obtain ⟨hChild, hSeed, hUnique, _⟩ := facts hPrimes hCore hBalance
  have hp11953 := hSeed 11953 (by norm_num) (by decide) (by decide) hSmall
  have hp134129 := hSeed 134129 (by norm_num) (by decide) (by decide) hLarge
  have hp139 := hChild 139 (by norm_num) (by decide) (by decide) 11953 hp11953 (by decide)
  exact (by decide : (139 : ℕ) ≠ 134129)
    (hUnique 5 (by norm_num) (by decide) (by decide)
      139 hp139 134129 hp134129 (by decide) (by decide))
