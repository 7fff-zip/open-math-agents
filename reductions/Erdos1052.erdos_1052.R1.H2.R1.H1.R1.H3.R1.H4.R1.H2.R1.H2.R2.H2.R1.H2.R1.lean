import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R2.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R2.H2.R1.H2
-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src two_src)

private theorem odd_component_dvd {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hc : d.Coprime 2)
    (hd : d ∣ 1 + p ^ n.factorization p) : d ∣ n :=
  hc.dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hp hd)

private theorem repeated_of_even_exponent {n p : ℕ} {S : Finset ℕ}
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2)
    (he : n.factorization p % 2 = 0) : p ∈ S := by
  obtain ⟨hprime, hdvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hpos := hprime.factorization_pos_of_dvd hn0 hdvd
  exact (hS p).2 ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn0).2 (by omega)⟩

private theorem forced_repeated {n p d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hpar : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hp : p ∈ n.primeFactors) (hd : d.Prime) (hd2 : d ≠ 2) (hd3 : d % 3 = 2)
    (hc : d.Coprime 2) (hdvd : d ∣ 1 + p ^ n.factorization p) : d ∈ S := by
  have hmem : d ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hd, odd_component_dvd hn hp hc hdvd, hn.2.ne'⟩
  exact repeated_of_even_exponent hS hmem hd2 (hpar d hmem hd3)

-- The exponent of 193 is even. An exponent congruent to 2 modulo 4 forces 5^4 and 149^2.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 16 = 8 → 18913 ∈ n.primeFactors → 184417 ∈ n.primeFactors →
    n.factorization 18913 = 1 → 7 ∈ S → 193 ∈ n.primeFactors →
    (184417 ∈ S ∨ (n.factorization 184417 = 1 ∧ 41 ∈ S ∧ 173 ∈ S ∧ 13 ∈ n.primeFactors)) →
    n.factorization 193 % 2 = 0 → 193 ∈ S →
    (n.factorization 193 % 4 = 2 → 5 ^ 4 ∣ n ∧ 149 ∈ S) →
    padicValNat 2 n ≤ A

-- The exponent of 193 is odd and that of 97 is even. The latter can force 5^2 and 941^2.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 16 = 8 → 18913 ∈ n.primeFactors → 184417 ∈ n.primeFactors →
    n.factorization 18913 = 1 → 7 ∈ S → 193 ∈ n.primeFactors →
    (184417 ∈ S ∨ (n.factorization 184417 = 1 ∧ 41 ∈ S ∧ 173 ∈ S ∧ 13 ∈ n.primeFactors)) →
    n.factorization 193 % 2 = 1 → n.factorization 97 % 2 = 0 → 97 ∈ S →
    (n.factorization 97 % 4 = 2 → 5 ∈ S ∧ 941 ∈ S) →
    padicValNat 2 n ≤ A

-- Both exponents are odd. The components at 97 and 18913 each contribute a factor of 7^2.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 16 = 8 → 18913 ∈ n.primeFactors → 184417 ∈ n.primeFactors →
    n.factorization 18913 = 1 → 7 ∈ S → 193 ∈ n.primeFactors →
    (184417 ∈ S ∨ (n.factorization 184417 = 1 ∧ 41 ∈ S ∧ 173 ∈ S ∧ 13 ∈ n.primeFactors)) →
    n.factorization 193 % 2 = 1 → 97 ∈ n.primeFactors →
    n.factorization 97 % 2 = 1 → 7 ^ 4 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn S hS hsize hkernel h3 heven hlarge hsimple hpar hseed
    hcount hbalance hmod h17 hnot17 hnosimple hsupplier h8 h18913 h184417
    he18913 h7 h193 hcases
  have hn0 : n ≠ 0 := hn.2.ne'
  by_cases he193 : n.factorization 193 % 2 = 0
  · have hs193 := repeated_of_even_exponent hS h193 (by decide) he193
    have hforced : n.factorization 193 % 4 = 2 → 5 ^ 4 ∣ n ∧ 149 ∈ S := by
      intro h
      have hd := one_add_pow_dvd_of_odd_mul (z := 193) (e0 := 2) h
      have h125 : 5 ^ 3 ∣ n :=
        odd_component_dvd hn h193 (by decide) ((by decide : 5 ^ 3 ∣ 1 + 193 ^ 2).trans hd)
      have h5mem : 5 ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by decide, (by decide : 5 ∣ 5 ^ 3).trans h125, hn0⟩
      have h5even := hpar 5 h5mem (by decide)
      have h5ge := (Nat.prime_five.pow_dvd_iff_le_factorization hn0).mp h125
      exact ⟨(Nat.prime_five.pow_dvd_iff_le_factorization hn0).mpr (by omega),
        forced_repeated hn hS hpar h193 (by norm_num) (by decide) (by decide) (by decide)
          ((by decide : 149 ∣ 1 + 193 ^ 2).trans hd)⟩
    exact (hA n hn S hS hsize hkernel h3 heven hlarge hsimple hpar hseed hcount hbalance
      hmod h17 hnot17 hnosimple hsupplier h8 h18913 h184417 he18913 h7 h193 hcases
      he193 hs193 hforced).trans (le_max_left _ _)
  · have ho193 : n.factorization 193 % 2 = 1 := by omega
    have hd := one_add_pow_dvd_of_odd_mul (z := 193) (e0 := 1) ho193
    have h97dvd : 97 ∣ n :=
      odd_component_dvd hn h193 (by decide) ((by decide : 97 ∣ 1 + 193 ^ 1).trans hd)
    have h97 : 97 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h97dvd, hn0⟩
    by_cases he97 : n.factorization 97 % 2 = 0
    · have hs97 := repeated_of_even_exponent hS h97 (by decide) he97
      have hforced : n.factorization 97 % 4 = 2 → 5 ∈ S ∧ 941 ∈ S := by
        intro h
        have hd' := one_add_pow_dvd_of_odd_mul (z := 97) (e0 := 2) h
        exact ⟨forced_repeated hn hS hpar h97 (by decide) (by decide) (by decide) (by decide)
            ((by decide : 5 ∣ 1 + 97 ^ 2).trans hd'),
          forced_repeated hn hS hpar h97 (by norm_num) (by decide) (by decide) (by decide)
            ((by decide : 941 ∣ 1 + 97 ^ 2).trans hd')⟩
      exact (hB n hn S hS hsize hkernel h3 heven hlarge hsimple hpar hseed hcount hbalance
        hmod h17 hnot17 hnosimple hsupplier h8 h18913 h184417 he18913 h7 h193 hcases
        ho193 he97 hs97 hforced).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have ho97 : n.factorization 97 % 2 = 1 := by omega
      have h49a : 49 ∣ 1 + 18913 ^ n.factorization 18913 := by rw [he18913]; decide
      have h49b : 49 ∣ 1 + 97 ^ n.factorization 97 :=
        (by decide : 49 ∣ 1 + 97 ^ 1).trans
          (one_add_pow_dvd_of_odd_mul (e0 := 1) ho97)
      have h2401 : 7 ^ 4 ∣ n :=
        (by decide : (7 ^ 4).Coprime 2).dvd_of_dvd_mul_left
          (two_src hn h18913 h97 (by decide) h49a h49b)
      exact (hC n hn S hS hsize hkernel h3 heven hlarge hsimple hpar hseed hcount hbalance
        hmod h17 hnot17 hnosimple hsupplier h8 h18913 h184417 he18913 h7 h193 hcases
        ho193 h97 ho97 h2401).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1
