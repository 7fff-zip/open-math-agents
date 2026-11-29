import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1

/-!
The dyadic exponent is already 512 modulo 1024, so modulo 2048 it is
512 or 1536. Each residue gets its own upper bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1

private theorem mod2048_of_mod1024 {a : ℕ} (h : a % 1024 = 512) :
    a % 2048 = 512 ∨ a % 2048 = 1536 := by
  have ha : a = 1024 * (a / 1024) + 512 := by
    have hdiv := (Nat.div_add_mod a 1024).symm
    rwa [h] at hdiv
  omega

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
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 1024 = 512 →
    2424833 ^ 4 ∣ n → n.factorization 2424833 % 16 ≠ 8 →
    ((n.factorization 2424833 % 64 = 32 ∧
      (5619305729 ^ 16 ∣ n ∧ 16 ∣ n.factorization 5619305729 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 5619305729) =
          n.factorization 5619305729)) ∨
     (n.factorization 2424833 % 128 = 64 ∧
      (151553 ^ 8 ∣ n ∧ 8 ∣ n.factorization 151553 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 151553) =
          n.factorization 151553))) →
    padicValNat 2 n % 2048 = 512 → padicValNat 2 n ≤ A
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
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 1024 = 512 →
    2424833 ^ 4 ∣ n → n.factorization 2424833 % 16 ≠ 8 →
    ((n.factorization 2424833 % 64 = 32 ∧
      (5619305729 ^ 16 ∣ n ∧ 16 ∣ n.factorization 5619305729 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 5619305729) =
          n.factorization 5619305729)) ∨
     (n.factorization 2424833 % 128 = 64 ∧
      (151553 ^ 8 ∣ n ∧ 8 ∣ n.factorization 151553 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 151553) =
          n.factorization 151553))) →
    padicValNat 2 n % 2048 = 1536 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hsq S hs hfloor hprod h4d h3n h5 h7 h19 hN h16 h64 h31 hsmall
    h223 h607 h48 hthick hc2 hc44 hge hex h1024 hpow hne16 hbranch
  rcases mod2048_of_mod1024 h1024 with h | h
  · exact (h1 n hn hsq S hs hfloor hprod h4d h3n h5 h7 h19 hN h16 h64 h31 hsmall
    h223 h607 h48 hthick hc2 hc44 hge hex h1024 hpow hne16 hbranch h).trans (le_max_left _ _)
  · exact (h2 n hn hsq S hs hfloor hprod h4d h3n h5 h7 h19 hN h16 h64 h31 hsmall
    h223 h607 h48 hthick hc2 hc44 hge hex h1024 hpow hne16 hbranch h).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
