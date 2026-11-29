import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R3.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R3.H2.R1.H1
-- Credit: @Nutcasey


/-!
Split the odd exponent of 3967 into the simple and repeated cases. Each excluded
divisor in the repeated case forces a prime below 15292 into the support.
That prime cannot occur simply because its successor is divisible by 31.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H1_R1

open scoped BigOperators

private theorem two_le_of_pos_ne_one {e : ℕ} (hpos : 0 < e) (hne : e ≠ 1) : 2 ≤ e := by
  omega

private theorem modular_seed {p d : ℕ} (h : (1 : ZMod p) + (3967 : ZMod p) ^ d = 0) :
    p ∣ 1 + (3967 : ℕ) ^ d := by
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  push_cast
  exact h

private theorem exclude_divisor {n p d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hspec : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (h3967 : 3967 ∣ n) (hodd : Odd (n.factorization 3967))
    (hfloor : ∀ q ∈ S.erase 3967, 15292 ≤ q)
    (hno31 : ∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q)
    (hp : p.Prime) (hne : p ≠ 3967) (hp2 : p ≠ 2) (hsmall : p < 15292)
    (h31 : 31 ∣ 1 + p) (hseed : p ∣ 1 + (3967 : ℕ) ^ d) :
    ¬ d ∣ n.factorization 3967 := by
  rintro ⟨v, hv⟩
  have hvOdd : Odd v := (Nat.odd_mul.mp (hv ▸ hodd)).2
  have hterm : p ∣ 1 + 3967 ^ n.factorization 3967 := by
    refine hseed.trans ?_
    rw [hv, pow_mul]
    simpa only [one_pow] using hvOdd.nat_add_dvd_pow_add_pow 1 (3967 ^ d)
  have hn0 : n ≠ 0 := hn.2.ne'
  have hseedPrime : Nat.Prime 3967 := by norm_num
  have h3967mem := Nat.mem_primeFactors.mpr ⟨hseedPrime, h3967, hn0⟩
  have hpTwoN : p ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact hterm.trans (Finset.dvd_prod_of_mem _ h3967mem)
  have hpn : p ∣ n := (hp.dvd_mul.mp hpTwoN).resolve_left (fun hd =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
  have hpmem := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have he : n.factorization p ≠ 1 := by
    intro he
    exact hno31 p hpmem hne (by simpa only [he, pow_one] using h31)
  have hpos := hp.factorization_pos_of_dvd hn0 hpn
  have hps : p ∈ S := (hspec p).mpr
    ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn0).mpr (two_le_of_pos_ne_one hpos he)⟩
  exact (not_le_of_gt hsmall) (hfloor p (Finset.mem_erase.mpr ⟨hne, hps⟩))

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2626 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    2 ≤ (S.erase 3967).card →
    (3967 ∈ S → (S.card = 3 ∨ S.card = 4) ∧ ∀ z ∈ S.erase 3967, 15292 ≤ z) →
    Odd (n.factorization 3967) →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29, 31, 41, 47, 53, 59, 71, 73, 79, 173, 193, 233} : Finset ℕ),
      ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    n.factorization 3967 = 1 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2626 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    2 ≤ (S.erase 3967).card →
    (3967 ∈ S → (S.card = 3 ∨ S.card = 4) ∧ ∀ z ∈ S.erase 3967, 15292 ≤ z) →
    Odd (n.factorization 3967) →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29, 31, 41, 47, 53, 59, 71, 73, 79, 173, 193, 233} : Finset ℕ),
      ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    3967 ∈ S →
    (∀ d ∈ ({409, 541, 743, 1673, 5579, 6881} : Finset ℕ), ¬ d ∣ n.factorization 3967) →
    padicValNat 2 n ≤ A

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1.H1 := by
  rintro ⟨A, simple⟩ ⟨B, repeated⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hspec hcoreFloor hratio h16 h32 h3 h5 h7 h19 h31 h223 h607 h3967
    h433 h991 h1213 h1783 hsmall hsuperset hcard hfloor hodd hexcluded hno31
  by_cases he : n.factorization 3967 = 1
  · exact (simple n hn hns S hspec hcoreFloor hratio h16 h32 h3 h5 h7 h19 h31 h223 h607 h3967
      h433 h991 h1213 h1783 hsmall hsuperset hcard hfloor hodd hexcluded hno31 he).trans
      (le_max_left A B)
  · have hp : Nat.Prime 3967 := by norm_num
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' h3967
    have hmem : 3967 ∈ S := (hspec 3967).mpr
      ⟨hp, by decide, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr
        (two_le_of_pos_ne_one hpos he)⟩
    have hotherFloor := (hfloor hmem).2
    have hnew : ∀ d ∈ ({409, 541, 743, 1673, 5579, 6881} : Finset ℕ),
        ¬ d ∣ n.factorization 3967 := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact exclude_divisor hn hspec h3967 hodd hotherFloor hno31
          (p := 4091) (by norm_num) (by decide) (by decide) (by decide)
          (by decide) (modular_seed (by reduce_mod_char))
      · exact exclude_divisor hn hspec h3967 hodd hotherFloor hno31
          (p := 11903) (by norm_num) (by decide) (by decide) (by decide)
          (by decide) (modular_seed (by reduce_mod_char))
      · exact exclude_divisor hn hspec h3967 hodd hotherFloor hno31
          (p := 1487) (by norm_num) (by decide) (by decide) (by decide)
          (by decide) (modular_seed (by reduce_mod_char))
      · exact exclude_divisor hn hspec h3967 hodd hotherFloor hno31
          (p := 3347) (by norm_num) (by decide) (by decide) (by decide)
          (by decide) (modular_seed (by reduce_mod_char))
      · exact exclude_divisor hn hspec h3967 hodd hotherFloor hno31
          (p := 11159) (by norm_num) (by decide) (by decide) (by decide)
          (by decide) (modular_seed (by reduce_mod_char))
      · exact exclude_divisor hn hspec h3967 hodd hotherFloor hno31
          (p := 13763) (by norm_num) (by decide) (by decide) (by decide)
          (by decide) (modular_seed (by reduce_mod_char))
    exact (repeated n hn hns S hspec hcoreFloor hratio h16 h32 h3 h5 h7 h19 h31 h223 h607 h3967
      h433 h991 h1213 h1783 hsmall hsuperset hcard hfloor hodd hexcluded hno31 hmem hnew).trans
      (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H1_R1
