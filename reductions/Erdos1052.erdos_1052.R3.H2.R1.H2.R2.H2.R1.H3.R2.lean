import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1

/-!
The 2-adic exponent is 0, 1, 2, or 3 modulo 4. Each residue gets its own bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R2

private theorem mod4_cover (a : ℕ) :
    a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by
  have hlt : a % 4 < 4 := Nat.mod_lt a (by decide)
  omega

private theorem le_sum (a b c d : ℕ) :
    a ≤ a + b + c + d ∧ b ≤ a + b + c + d ∧
      c ≤ a + b + c + d ∧ d ≤ a + b + c + d := by
  omega

def H1 : Prop :=
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ 2 ∣ n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  (∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    padicValNat 2 n % 4 = 0 → padicValNat 2 n ≤ A)
def H2 : Prop :=
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ 2 ∣ n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  (∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    padicValNat 2 n % 4 = 1 → padicValNat 2 n ≤ A)
def H3 : Prop :=
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ 2 ∣ n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  (∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A)
def H4 : Prop :=
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ 2 ∣ n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1) →
  (∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    padicValNat 2 n % 4 = 3 → padicValNat 2 n ≤ A)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1.H3 := by
  intro h0 h1 h2 h3 heuler hfact
  obtain ⟨A0, k0⟩ := h0 heuler hfact
  obtain ⟨A1, k1⟩ := h1 heuler hfact
  obtain ⟨A2, k2⟩ := h2 heuler hfact
  obtain ⟨A3, k3⟩ := h3 heuler hfact
  refine ⟨A0 + A1 + A2 + A3, ?_⟩
  intro n hn h7
  have hs := le_sum A0 A1 A2 A3
  rcases mod4_cover (padicValNat 2 n) with h | h | h | h
  · exact (k0 n hn h7 h).trans hs.1
  · exact (k1 n hn h7 h).trans hs.2.1
  · exact (k2 n hn h7 h).trans hs.2.2.1
  · exact (k3 n hn h7 h).trans hs.2.2.2

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R2
