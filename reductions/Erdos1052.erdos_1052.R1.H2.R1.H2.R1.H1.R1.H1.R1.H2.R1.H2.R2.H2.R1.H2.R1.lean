import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1 (dvd_of_shift_mod not_dvd_unlisted)
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/-- A forced prime whose successor has a forbidden odd divisor must occur with exponent at least two. -/
private theorem repeated_of_forbidden_successor {n r t : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n)
    (ht : t.Prime) (ht2 : t ≠ 2) (htd : t ∣ r + 1) (hforbidden : ¬ t ∣ n) : r ∈ S := by
  by_contra hout
  have hpos := hr.factorization_pos_of_dvd hn.2.ne' hrn
  have hlt : ¬ 2 ≤ n.factorization r := fun h =>
    hout ((hS r).mpr ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  have hone : n.factorization r = 1 := by omega
  have hmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩
  have hsource : t ∣ 1 + r ^ n.factorization r := by simpa [hone, add_comm] using htd
  have hprod : t ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact hsource.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem)
  exact hforbidden (((Nat.coprime_primes ht Nat.prime_two).mpr ht2).dvd_of_dvd_mul_left hprod)

private theorem divisible_sixty_four {e : ℕ} (h0 : e % 2 ≠ 1) (h1 : e % 4 ≠ 2)
    (h2 : e % 8 ≠ 4) (h3 : e % 16 ≠ 8) (h4 : e % 32 ≠ 16) (h5 : e % 64 ≠ 32) :
    64 ∣ e := by
  apply Nat.dvd_of_mod_eq_zero
  omega

-- After removing valuations 0, 1, 2 and 4 of the exponent of 137089,
-- the remaining branches have valuation 3, valuation 5 or valuation at least 6.

/-- The exponent has 2-adic valuation three. -/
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
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 128 = 64 → (∀ d ∈ ({3, 13} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    274177 ∉ S → 137089 ∈ S → n.factorization 137089 % 4 ≠ 2 → n.factorization 137089 % 8 ≠ 4 →
    n.factorization 137089 % 32 ≠ 16 → n.factorization 137089 % 256 ≠ 128 →
    n.factorization 137089 % 16 = 8 →
    padicValNat 2 n ≤ A

/-- The exponent has 2-adic valuation five, forcing two additional repeated primes. -/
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
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 128 = 64 → (∀ d ∈ ({3, 13} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    274177 ∉ S → 137089 ∈ S → n.factorization 137089 % 4 ≠ 2 → n.factorization 137089 % 8 ≠ 4 →
    n.factorization 137089 % 32 ≠ 16 → n.factorization 137089 % 256 ≠ 128 →
    n.factorization 137089 % 64 = 32 → 85121 ∈ S → 168449 ∈ S →
    padicValNat 2 n ≤ A

/-- The exponent is divisible by 64, with valuation eight excluded. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 128 = 64 → (∀ d ∈ ({3, 13} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    274177 ∉ S → 137089 ∈ S → n.factorization 137089 % 4 ≠ 2 → n.factorization 137089 % 8 ≠ 4 →
    n.factorization 137089 % 32 ≠ 16 → n.factorization 137089 % 256 ≠ 128 →
    64 ∣ n.factorization 137089 → n.factorization 137089 % 512 ≠ 256 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn hN S hS hFloor hProd hFour h3n h5 h7 h19 hEnlarge hSixteen hSixtyFour h31
    hSmall h223 h607 h3967 h64le hMassHi h25000 hN8191 h7933 hN7933sq hOneTwentyEight
    hD hMb hOr hCard h8e hE32 hE128 hA hB hB4 hB8 hB32 hB256
  have hp := ((hS 137089).mp hB).1
  have hpn : 137089 ∣ n := (dvd_pow_self 137089 (by norm_num)).trans ((hS 137089).mp hB).2.2
  have hEven : n.factorization 137089 % 2 ≠ 1 := by
    intro hOdd
    have hrn := dvd_of_shift_mod (v := 0) (r := 13709) hn hp hpn hOdd
      (by norm_num) (by norm_num) (by decide)
    have hmem := repeated_of_forbidden_successor hn hS (r := 13709) (t := 457)
      (by norm_num) (by norm_num) hrn (by norm_num) (by norm_num) (by decide)
      (not_dvd_unlisted n 457 hSmall (by norm_num) (by norm_num) (by norm_num))
    exact (by decide : ¬ 25000 ≤ 13709) (h25000 13709 hmem)
  have hB512 : n.factorization 137089 % 512 ≠ 256 := by
    intro hEight
    have hrn := dvd_of_shift_mod (v := 8) (r := 23041) hn hp hpn hEight
      (by norm_num) (by norm_num) (by decide)
    have hmem := repeated_of_forbidden_successor hn hS (r := 23041) (t := 41)
      (by norm_num) (by norm_num) hrn (by norm_num) (by norm_num) (by decide)
      (not_dvd_unlisted n 41 hSmall (by norm_num) (by norm_num) (by norm_num))
    exact (by decide : ¬ 25000 ≤ 23041) (h25000 23041 hmem)
  by_cases hThree : n.factorization 137089 % 16 = 8
  · exact (h1 n hn hN S hS hFloor hProd hFour h3n h5 h7 h19 hEnlarge hSixteen hSixtyFour h31
      hSmall h223 h607 h3967 h64le hMassHi h25000 hN8191 h7933 hN7933sq hOneTwentyEight
      hD hMb hOr hCard h8e hE32 hE128 hA hB hB4 hB8 hB32 hB256 hThree).trans (le_max_left _ _)
  · by_cases hFive : n.factorization 137089 % 64 = 32
    · have h85121 := dvd_of_shift_mod (v := 5) (r := 85121) hn hp hpn hFive
        (by norm_num) (by norm_num) (by decide)
      have h168449 := dvd_of_shift_mod (v := 5) (r := 168449) hn hp hpn hFive
        (by norm_num) (by norm_num) (by decide)
      have h85121S := repeated_of_forbidden_successor hn hS (r := 85121) (t := 4729)
        (by norm_num) (by norm_num) h85121 (by norm_num) (by norm_num) (by decide)
        (not_dvd_unlisted n 4729 hSmall (by norm_num) (by norm_num) (by norm_num))
      have h168449S := repeated_of_forbidden_successor hn hS (r := 168449) (t := 1123)
        (by norm_num) (by norm_num) h168449 (by norm_num) (by norm_num) (by decide)
        (not_dvd_unlisted n 1123 hSmall (by norm_num) (by norm_num) (by norm_num))
      exact (h2 n hn hN S hS hFloor hProd hFour h3n h5 h7 h19 hEnlarge hSixteen hSixtyFour h31
        hSmall h223 h607 h3967 h64le hMassHi h25000 hN8191 h7933 hN7933sq hOneTwentyEight
        hD hMb hOr hCard h8e hE32 hE128 hA hB hB4 hB8 hB32 hB256 hFive h85121S h168449S).trans
        ((le_max_left A2 A3).trans (le_max_right A1 _))
    · have hHigh := divisible_sixty_four hEven hB4 hB8 hThree hB32 hFive
      exact (h3 n hn hN S hS hFloor hProd hFour h3n h5 h7 h19 hEnlarge hSixteen hSixtyFour h31
        hSmall h223 h607 h3967 h64le hMassHi h25000 hN8191 h7933 hN7933sq hOneTwentyEight
        hD hMb hOr hCard h8e hE32 hE128 hA hB hB4 hB8 hB32 hB256 hHigh hB512).trans
        ((le_max_right A2 A3).trans (le_max_right A1 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1
