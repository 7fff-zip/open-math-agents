import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Credit: @alanaut24; normalization uses @drdedge's accepted component method.
-- Normalize the prime support once; split the resulting large prime exponent
-- into its two possible nonzero odd residue classes modulo six.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 2 = 1 → 2 ^ 80 < padicValNat 2 n →
    ∃ P : Finset ℕ, (padicValNat 2 n).Prime ∧
      (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) ∧
      ((2 ^ padicValNat 2 n + 1) * 256 * (∏ p ∈ P, (p + 1)) =
        2 ^ (padicValNat 2 n + 1) * 243 * (∏ p ∈ P, p)) ∧
      (∀ q ∈ P, q ∣ 2 ^ padicValNat 2 n + 1 → 2 ^ 81 ≤ q)

def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 5 → False

def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 1 → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h5 h1mod
  refine ⟨2 ^ 80, ?_⟩
  intro n hn hsole hseven h262 hodd hsmall hcount hlarge
  by_contra! hbig
  obtain ⟨P, hp, hP, E, hfloor⟩ := h1 n hn hsole hseven hodd hbig
  have hgt : 3 < padicValNat 2 n :=
    (by decide : 3 < (2 : ℕ) ^ 80).trans hbig
  have hn3 : padicValNat 2 n % 3 ≠ 0 := by
    intro hz
    have hd : 3 ∣ padicValNat 2 n := Nat.dvd_of_mod_eq_zero hz
    rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
  have hclass : padicValNat 2 n % 6 = 1 ∨ padicValNat 2 n % 6 = 5 := by omega
  rcases hclass with hmod | hmod
  · exact h1mod (padicValNat 2 n) P hp hbig hP E hfloor hmod
  · exact h5 (padicValNat 2 n) P hp hbig hP E hfloor hmod

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3
