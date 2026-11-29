import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1

/-! A small-prime sieve on the exponent of the forced Fermat prime 65537. -/

namespace OMA.FermatExponent

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private theorem successor_dvd {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (pn : p ∣ n) (rp : r.Prime) (r2 : r ≠ 2)
    (hr : r ∣ 1 + p ^ n.factorization p) : r ∣ n := by
  have pm := Nat.mem_primeFactors.mpr ⟨pp, pn, hn.2.ne'⟩
  have full := hr.trans (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) pm)
  rw [prod_eq_two_mul hn] at full
  exact (rp.dvd_mul.mp full).resolve_left (fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h))

private theorem add_pow_dvd {z d e : ℕ} (he : e % (2 * d) = d) :
    1 + z ^ d ∣ 1 + z ^ e := by
  have de : e = d * (2 * (e / (2 * d)) + 1) := by
    have eq := Nat.div_add_mod e (2 * d)
    rw [he] at eq
    calc e = 2 * d * (e / (2 * d)) + d := eq.symm
      _ = _ := by ring
  rw [de, pow_mul]
  simpa [add_comm] using (show Odd (2 * (e / (2 * d)) + 1) from ⟨e / (2*d), rfl⟩).nat_add_dvd_pow_add_pow (z^d) 1

private theorem small_forbidden {p n : ℕ} (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (pp : p.Prime) (h : p < 2100) (ne : p ∉ ({2,3,5,7,19,31,223,607} : Finset ℕ)) : ¬ p ∣ n :=
  fun pd => ne (by simpa only [Finset.mem_insert, Finset.mem_singleton] using small p pp pd h)

private theorem exclude_window {n d q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (pn : 65537 ∣ n) (qp : q.Prime) (q2 : q ≠ 2) (qlt : q < 2100)
    (ne : q ∉ ({2,3,5,7,19,31,223,607} : Finset ℕ)) (qd : q ∣ 1 + 65537 ^ d) :
    n.factorization 65537 % (2*d) ≠ d := by
  intro h
  exact small_forbidden small qp qlt ne
    (successor_dvd hn (by norm_num) pn qp q2 (qd.trans (add_pow_dvd h)))

/-- At e = 2 modulo 4, the Fermat component and the simple 19 component
both supply 5, which can occur only once in a simple odd component. -/
private theorem exclude_two {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) (large : ∀ q ∈ S, 128 ≤ q)
    (h19 : 19 ∣ n) (hF : 65537 ∣ n) : n.factorization 65537 % 4 ≠ 2 := by
  intro h
  have p5 : Nat.Prime 5 := by decide
  have p19 : Nat.Prime 19 := by decide
  have pF : Nat.Prime 65537 := by norm_num
  have noSquare (q : ℕ) (qp : q.Prime) (q2 : q ≠ 2) (qsmall : q < 128) : ¬ q ^ 2 ∣ n := by
    intro hq
    exact (not_le_of_gt qsmall) (large q ((hs q).mpr ⟨qp, q2, hq⟩))
  have positive := p19.factorization_pos_of_dvd hn.2.ne' h19
  have simple : n.factorization 19 = 1 := by
    by_contra different
    exact noSquare 19 p19 (by decide) (by decide) ((p19.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega))
  let P (p : ℕ) := 1 + p ^ n.factorization p
  have d19 : 5 ∣ P 19 := by simp only [P, simple, pow_one]; decide
  have dF : 5 ∣ P 65537 := (by decide : 5 ∣ 1 + 65537 ^ 2).trans (add_pow_dvd h)
  have sub : ({19, 65537} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨p19, h19, hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨pF, hF, hn.2.ne'⟩
  have d : 5 ^ 2 ∣ ∏ p ∈ ({19, 65537} : Finset ℕ), P p := by
    simpa only [Finset.prod_insert (by decide : 19 ∉ ({65537} : Finset ℕ)), Finset.prod_singleton, pow_two]
      using Nat.mul_dvd_mul d19 dF
  have all := d.trans (Finset.prod_dvd_prod_of_subset _ _ P sub)
  have two : 5 ^ 2 ∣ 2 * n := by simpa only [P, prod_eq_two_mul hn] using all
  have cop : (5 ^ 2 : ℕ).Coprime 2 := by decide
  exact noSquare 5 p5 (by decide) (by decide) (cop.dvd_of_dvd_mul_left two)

/-- For each listed d, the 65537 exponent cannot be d modulo 2d. -/
theorem excluded_levels {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) (large : ∀ q ∈ S, 128 ≤ q)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h19 : 19 ∣ n) (power : 65537 ^ 2 ∣ n) :
    ∀ d ∈ ({1, 2, 4, 8, 10, 14, 22, 32, 46, 48, 58, 64, 74, 86, 146, 186, 194, 202, 208, 234, 254, 262, 274, 278, 298, 306, 326, 386, 398, 402, 464, 498, 554, 618, 746, 848, 998, 1014, 1026} : Finset ℕ), n.factorization 65537 % (2*d) ≠ d := by
  have pn : 65537 ∣ n := (dvd_pow_self 65537 (by decide : 2 ≠ 0)).trans power
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_window hn small pn (q := 11) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_two hn hs large h19 pn
  · exact exclude_window hn small pn (q := 17) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 257) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 61) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 29) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 353) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 1409) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 1289) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 193) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 1277) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 641) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 149) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 173) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 1753) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 1117) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 389) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 809) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 1249) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 937) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 509) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 1049) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 1097) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 557) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 1789) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 613) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 653) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 773) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 797) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 1609) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 929) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 997) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 1109) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 1237) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 1493) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 1697) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 1997) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 2029) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact exclude_window hn small pn (q := 2053) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)

/-- After removing the six small inadmissible levels, the remaining powers of two
are exactly four or at least seven. -/
theorem phase_split {e : ℕ} (h1 : e % 2 ≠ 1) (h2 : e % 4 ≠ 2) (h4 : e % 8 ≠ 4)
    (h8 : e % 16 ≠ 8) (h32 : e % 64 ≠ 32) (h64 : e % 128 ≠ 64) :
    e % 32 = 16 ∨ 128 ∣ e := by
  have d2 : 2 ∣ e := by omega
  have d4 : 4 ∣ e := by omega
  have d8 : 8 ∣ e := by omega
  have d16 : 16 ∣ e := by omega
  by_cases h : e % 32 = 16
  · exact Or.inl h
  · have d32 : 32 ∣ e := by omega
    have d64 : 64 ∣ e := by omega
    exact Or.inr (by omega)

end OMA.FermatExponent

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H2
-- Credit: @kumagi

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1

open scoped BigOperators
open OMA.FermatExponent

/-- The 65537 exponent has exactly four powers of two. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    (∃ r ∈ S, r ≠ 65537 ∧ r < 2000000) →
    (∀ r ∈ S, r ≠ 65537 → r < 2000000 → ¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    (∀ d ∈ ({1, 2, 4, 8, 10, 14, 22, 32, 46, 48, 58, 64, 74, 86, 146, 186, 194, 202, 208, 234, 254, 262, 274, 278, 298, 306, 326, 386, 398, 402, 464, 498, 554, 618, 746, 848, 998, 1014, 1026} : Finset ℕ), n.factorization 65537 % (2*d) ≠ d) →
    n.factorization 65537 % 32 = 16 →
    padicValNat 2 n ≤ A

/-- The remaining 65537 exponents are divisible by 128. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    (∃ r ∈ S, r ≠ 65537 ∧ r < 2000000) →
    (∀ r ∈ S, r ≠ 65537 → r < 2000000 → ¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    (∀ d ∈ ({1, 2, 4, 8, 10, 14, 22, 32, 46, 48, 58, 64, 74, 86, 146, 186, 194, 202, 208, 234, 254, 262, 274, 278, 298, 306, 326, 386, 398, 402, 464, 498, 554, 618, 746, 848, 998, 1014, 1026} : Finset ℕ), n.factorization 65537 % (2*d) ≠ d) →
    128 ∣ n.factorization 65537 →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1.H2 := by
  rintro ⟨A, bA⟩ ⟨B, bB⟩
  refine ⟨max A B, ?_⟩
  intro n hn notSquare S hs large adm four h3 h5 h7 h19 next h16 n64 h31 small h607 h223 n3967
    h48 thick c2 c44 phase power no3 no7 h80 existsOther noSeed
  have sieve := excluded_levels hn hs (fun z hz => (large z hz).1) small h19 power
  let e := n.factorization 65537
  have e1 : e % 2 ≠ 1 := sieve 1 (by simp)
  have e2 : e % 4 ≠ 2 := sieve 2 (by simp)
  have e4 : e % 8 ≠ 4 := sieve 4 (by simp)
  have e8 : e % 16 ≠ 8 := sieve 8 (by simp)
  have e32 : e % 64 ≠ 32 := sieve 32 (by simp)
  have e64 : e % 128 ≠ 64 := sieve 64 (by simp)
  obtain h | h := phase_split e1 e2 e4 e8 e32 e64
  · exact (bA n hn notSquare S hs large adm four h3 h5 h7 h19 next h16 n64 h31 small h607 h223 n3967
      h48 thick c2 c44 phase power no3 no7 h80 existsOther noSeed sieve h).trans (le_max_left _ _)
  · exact (bB n hn notSquare S hs large adm four h3 h5 h7 h19 next h16 n64 h31 small h607 h223 n3967
      h48 thick c2 c44 phase power no3 no7 h80 existsOther noSeed sieve h).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1
