import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1
import Mathlib

/-!
# Evenness and the factor `2 ^ a + 1` as premises (`Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.R2`)

`H1` is a lemma about every unitary perfect number `n`, with `a = padicValNat 2 n`: `n` is even
(`0 < a`), and `2 ^ a + 1` divides the odd part `n / 2 ^ a`. Both follow from the balance equation
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`: an odd `n` would make the product
divisible by `2 ^ (number of prime factors)`, and for even `n` the odd factor `1 + 2 ^ a` divides
`2 ^ (a + 1) * (n / 2 ^ a)`.

`H2` is the step `R1.H2.R1.H2.R1.H1.R2.H2.R1.H1` with these two facts as additional premises on `n`.
`main` discharges the premises from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R2

open scoped Classical

/-- Every unitary perfect number is even and `2 ^ a + 1` divides its odd part. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

/-- The step with evenness and the divisibility as premises. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 → 65537 ∈ S → 65537 ^ 2 ∣ n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1
  obtain ⟨B, hB⟩ := h2
  exact ⟨B, fun n hn => hB n hn (h1 n hn).1 (h1 n hn).2⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R2
