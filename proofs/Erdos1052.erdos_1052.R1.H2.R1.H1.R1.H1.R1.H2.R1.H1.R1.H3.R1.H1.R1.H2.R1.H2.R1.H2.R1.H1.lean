import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! A binary exponent that is an odd multiple of 568 forces the simple prime
14254355329. The eleventh power of three independently forces 67. Both
successors are divisible by 17, whereas the balance permits only one supplier. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
  (two_pow_add_one_dvd_of_odd_mul)

/-- Lucas certificate with the factorization of the candidate minus one. -/
private theorem supplier_prime : Nat.Prime 14254355329 := by
  refine lucas_primality _ (13 : ZMod 14254355329) ?_ (fun q hq hdiv => ?_)
  · change (13 : ZMod 14254355329) ^ 14254355328 = 1
    reduce_mod_char
  · have fac : 14254355329-1 = [2^7, 3^1, 71^1, 522827^1].prod := by decide
    rw [fac] at hdiv
    obtain ⟨x, hx, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (13 : ZMod 14254355329) ^ 7127177664 ≠ 1
      rw [show (13 : ZMod 14254355329) ^ 7127177664 = 14254355328 by reduce_mod_char]
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (13 : ZMod 14254355329) ^ 4751451776 ≠ 1
      rw [show (13 : ZMod 14254355329) ^ 4751451776 = 6219795169 by reduce_mod_char]
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (13 : ZMod 14254355329) ^ 200765568 ≠ 1
      rw [show (13 : ZMod 14254355329) ^ 200765568 = 12313507476 by reduce_mod_char]
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      change (13 : ZMod 14254355329) ^ 27264 ≠ 1
      rw [show (13 : ZMod 14254355329) ^ 27264 = 835828774 by reduce_mod_char]
      decide

/-- The two forced prime factors have the same odd successor divisor. -/
private theorem overlappingSuppliers {a : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (eqn : (2^a+1)*(1+3^11)*∏ p ∈ P, (p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (residue : a % 1136 = 568) : False := by
  have h3 : ∀ t : ℕ, t.Prime → t ∣ 3^11 → t ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨_, binary, unique, _, _, _, ternary, _⟩ := facts hp h3 eqn
  have first := ternary 67 (by norm_num) (by decide) (by decide) (by decide)
  have powDvd := two_pow_add_one_dvd_of_odd_mul (d := 568) residue
  have fixed : 14254355329 ∣ 2^568+1 := by
    rw [show (2 : ℕ)^568 = (2^200)^2 * 2^168 by rw [← pow_mul, ← pow_add]]
    norm_num
  have second := binary 14254355329 supplier_prime (by decide) (by decide)
    (dvd_trans fixed powDvd)
  have same := unique 17 (by norm_num) (by decide) (by decide) 67 first 14254355329 second
    (by decide) (by decide)
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, fun n h only exponent _ _ _ residue _ _ _ _ _ => ?_⟩
  have nonzero := h.2.ne'
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have prime := Nat.prime_of_mem_primeFactors hp
    have pos := prime.factorization_pos_of_dvd nonzero (Nat.dvd_of_mem_primeFactors hp)
    have small : ¬ 2 ≤ n.factorization p := fun big =>
      h3 ((only p).mp ⟨prime,h2,(prime.pow_dvd_iff_le_factorization nonzero).mpr big⟩)
    omega
  have hmem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),nonzero⟩
  obtain ⟨hp, eqn⟩ := kernel_balance_one h hmem (by decide) simple
  rw [exponent, Nat.factorization_def n Nat.prime_two] at eqn
  exact (overlappingSuppliers hp eqn residue).elim
