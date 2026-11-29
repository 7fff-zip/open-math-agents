import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Two distinct odd primes of exponent one with successors divisible by three
would contribute a factor of nine to the unitary divisor sum. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro q hq hq2 hq5 hq3 U _ _ _ _ _
  refine ⟨max 5 q, 0, le_max_left _ _, ?_⟩
  intro n hn _ p hp hlarge hres
  obtain ⟨hperfect, hrepeated, _, _, _, _, hqn⟩ := hn
  have hn0 : n ≠ 0 := hperfect.2.ne'
  have hqmem := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
  have hpq : p ≠ q := by omega
  have hs := (simple_of_unique_repeated hn0 hrepeated).2
  have heq := hs q hqmem hq2 hq5
  have hep := hs p hp (by omega) (by omega)
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hp, hqmem⟩
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
  rw [prod_eq_two_mul hperfect] at hd
  simp [hpq, heq, hep] at hd
  have h3p : 3 ∣ 1 + p := by omega
  have h3q : 3 ∣ 1 + q := by omega
  have h9 : 9 ∣ 2 * n := (Nat.mul_dvd_mul h3p h3q).trans hd
  have hnine : (3 : ℕ)^2 ∣ n := (show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left h9
  have bad := (hrepeated 3).mp ⟨by decide, by decide, hnine⟩
  omega

