import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# Evenness and the factor `2 ^ a + 1` as premises (`Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R3.H3.R1`)

`H1` is a lemma about every unitary perfect number `n`, with `a = padicValNat 2 n`: `n` is even
(`0 < a`), and `2 ^ a + 1` divides the odd part `n / 2 ^ a`. Both follow from the balance equation
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`: an odd `n` would make the product
divisible by `2 ^ (number of prime factors)`, and for even `n` the odd factor `1 + 2 ^ a` divides
`2 ^ (a + 1) * (n / 2 ^ a)`.

`H2` is the step `R1.H2.R1.H2.R2.H2.R3.H3` with these two facts as additional premises on `n`.
`main` discharges the premises from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3_H3_R1

/-- Every unitary perfect number is even and `2 ^ a + 1` divides its odd part. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

/-- The step with evenness and the divisibility as premises. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    4 ≤ padicValNat 2 n → n.factorization 3 = 1 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∉ ((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2) →
    (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3.H3 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3.H3
  obtain ⟨B, hB⟩ := h2
  exact ⟨B, fun n hn => hB n hn (h1 n hn).1 (h1 n hn).2⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3_H3_R1
