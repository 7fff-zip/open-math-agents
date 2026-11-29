import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-!
The binary exponent is 8 mod 16, so modulo 32 it is 8 or 24.
Each residue gets its own bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R3

private theorem mod32_of_mod16 {n : ℕ} (h : n % 16 = 8) : n % 32 = 8 ∨ n % 32 = 24 := by
  have hlt : n % 32 < 32 := Nat.mod_lt n (by decide)
  have h16 : 16 ∣ 32 := by decide
  have hmod : (n % 32) % 16 = 8 := by
    rw [Nat.mod_mod_of_dvd n h16, h]
  omega

private theorem le_sum (a b : ℕ) : a ≤ a + b ∧ b ≤ a + b := by
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    5 ∣ n → 19 ∣ n → 7 ∣ n → 31 ∣ n → 223 ∣ n → ¬ 607 ∣ n →
    991 ∣ n → 1783 ∣ n → 4111 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ) ∨ 3529 ≤ q) →
    (∀ d ∈ ({3, 7, 29, 31, 37, 43, 53, 67, 103, 113} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    padicValNat 2 n % 32 = 8 → padicValNat 2 n ≤ A
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    5 ∣ n → 19 ∣ n → 7 ∣ n → 31 ∣ n → 223 ∣ n → ¬ 607 ∣ n →
    991 ∣ n → 1783 ∣ n → 4111 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q ∈ ({2, 257, 3, 5, 7, 19, 31, 223, 991, 1783, 4111} : Finset ℕ) ∨ 3529 ≤ q) →
    (∀ d ∈ ({3, 7, 29, 31, 37, 43, 53, 67, 103, 113} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    padicValNat 2 n % 32 = 24 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨A1, k1⟩ := h1
  obtain ⟨A2, k2⟩ := h2
  refine ⟨A1 + A2, ?_⟩
  intro n hup hsq h257 h16 h24 h5 h19 h7 h31 h223 h607 h991 h1783 h4111 hsupp hforb
  have hs := le_sum A1 A2
  rcases mod32_of_mod16 h16 with h | h
  · exact (k1 n hup hsq h257 h16 h24 h5 h19 h7 h31 h223 h607 h991 h1783 h4111 hsupp hforb h).trans hs.1
  · exact (k2 n hup hsq h257 h16 h24 h5 h19 h7 h31 h223 h607 h991 h1783 h4111 hsupp hforb h).trans hs.2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R3
