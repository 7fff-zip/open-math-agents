import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1_H2_R1


namespace Case409Cert

theorem prime_729301 : Nat.Prime 729301 := by
  refine lucas_primality 729301 (7 : ZMod 729301) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 729301 - 1 = [2^2, 3^1, 5^2, 11^1, 13^1, 17^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_55624103 : Nat.Prime 55624103 := by
  refine lucas_primality 55624103 (5 : ZMod 55624103) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 55624103 - 1 = [2^1, 17^1, 73^2, 307^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_76757 : Nat.Prime 76757 := by
  refine lucas_primality 76757 (2 : ZMod 76757) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 76757 - 1 = [2^2, 31^1, 619^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_1303947917 : Nat.Prime 1303947917 := by
  refine lucas_primality 1303947917 (2 : ZMod 1303947917) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 1303947917 - 1 = [2^2, 31^1, 137^1, 76757^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_76757).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_1481112700037870778417029 : Nat.Prime 1481112700037870778417029 := by
  refine lucas_primality 1481112700037870778417029 (2 : ZMod 1481112700037870778417029) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 1481112700037870778417029 - 1 = [2^2, 7^1, 729301^1, 55624103^1, 1303947917^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_729301).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_55624103).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_1303947917).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_26660028600681674011506523 : Nat.Prime 26660028600681674011506523 := by
  refine lucas_primality 26660028600681674011506523 (2 : ZMod 26660028600681674011506523) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 26660028600681674011506523 - 1 = [2^1, 3^2, 1481112700037870778417029^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_1481112700037870778417029).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_4905445262525428018117200233 : Nat.Prime 4905445262525428018117200233 := by
  refine lucas_primality 4905445262525428018117200233 (3 : ZMod 4905445262525428018117200233) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 4905445262525428018117200233 - 1 = [2^3, 23^1, 26660028600681674011506523^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_26660028600681674011506523).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_594023 : Nat.Prime 594023 := by
  refine lucas_primality 594023 (5 : ZMod 594023) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 594023 - 1 = [2^1, 11^1, 13^1, 31^1, 67^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_52859 : Nat.Prime 52859 := by
  refine lucas_primality 52859 (6 : ZMod 52859) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 52859 - 1 = [2^1, 13^1, 19^1, 107^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_153701 : Nat.Prime 153701 := by
  refine lucas_primality 153701 (3 : ZMod 153701) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 153701 - 1 = [2^2, 5^2, 29^1, 53^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_31267 : Nat.Prime 31267 := by
  refine lucas_primality 31267 (2 : ZMod 31267) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 31267 - 1 = [2^1, 3^4, 193^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_29390981 : Nat.Prime 29390981 := by
  refine lucas_primality 29390981 (10 : ZMod 29390981) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 29390981 - 1 = [2^2, 5^1, 47^1, 31267^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_31267).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_477572942758053959 : Nat.Prime 477572942758053959 := by
  refine lucas_primality 477572942758053959 (11 : ZMod 477572942758053959) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 477572942758053959 - 1 = [2^1, 52859^1, 153701^1, 29390981^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_52859).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_153701).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_29390981).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_176596029450915408652219208387 : Nat.Prime 176596029450915408652219208387 := by
  refine lucas_primality 176596029450915408652219208387 (5 : ZMod 176596029450915408652219208387) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 176596029450915408652219208387 - 1 = [2^1, 409^1, 761^1, 594023^1, 477572942758053959^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_594023).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_477572942758053959).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

end Case409Cert

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
  (two_pow_add_one_dvd_of_odd_mul)

namespace Case409

/-- The binary seed forces a prime whose successor is divisible by 13 and 139.
Both then supply 7, which has exponent one. -/
theorem exclude {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % 818 = 409) : False := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple (p : ℕ) (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (h3 : p ≠ 3) :
      n.factorization p = 1 := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun h =>
      h3 ((hs p).mp ⟨hpr, h2, (hpr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hs 3).mpr rfl).2.2
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, hbalance⟩ := kernel_balance_one hn h3pf (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at hbalance
  have hkernel : ∀ r : ℕ, r.Prime → r ∣ 3 ^ n.factorization 3 → r ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by decide)
  obtain ⟨shift, binary, unique, _, _, _, _, _⟩ := facts hP hkernel hbalance
  let A : ℕ := 176596029450915408652219208387
  let B : ℕ := 4905445262525428018117200233
  have hroot := two_pow_add_one_dvd_of_odd_mul (d := 409) ha
  have hA := binary A Case409Cert.prime_176596029450915408652219208387
    (by decide) (by decide) ((by decide +kernel : A ∣ 2 ^ 409 + 1).trans hroot)
  have hB := shift B Case409Cert.prime_4905445262525428018117200233
    (by decide) (by decide) A hA (by decide)
  have h13 := shift 13 (by decide) (by decide) (by decide) B hB (by decide)
  have h139 := shift 139 (by decide) (by decide) (by decide) B hB (by decide)
  exact (by decide : (13 : ℕ) ≠ 139) (unique 7 (by decide) (by decide) (by decide)
    13 h13 139 h139 (by decide) (by decide))

end Case409

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hs _ _ _ _ _ _ ha
  exact (Case409.exclude hn hs ha).elim
