import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2
import Mathlib

/-!
# The 2-adic exponent is below the odd part (`Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H1.R3`)

`H1` is a lemma about every unitary perfect number `n`, with `a = padicValNat 2 n`: `a < n / 2 ^ a`.
From the balance equation `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`, `n` is even and
the odd factor `2 ^ a + 1` divides the odd part `n / 2 ^ a`, so `a < 2 ^ a < 2 ^ a + 1 ≤ n / 2 ^ a`.

`H2` is the step `R1.H2.R1.H2.R1.H1.R2.H1` with the bound `a < n / 2 ^ a` as an additional premise on `n`.
`main` discharges the premises from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R3

open scoped Classical

/-- The 2-adic exponent of a unitary perfect number is smaller than its odd part. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n < n / 2 ^ padicValNat 2 n

/-- The step with the bound on the 2-adic exponent as a premise. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n < n / 2 ^ padicValNat 2 n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    ((∃ z ∈ S, 7 ∣ 1 + z ^ n.factorization z) ∨ (∃ z ∈ S, 19 ∣ 1 + z ^ n.factorization z)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.H1
  obtain ⟨B, hB⟩ := h2
  exact ⟨B, fun n hn => hB n hn (h1 n hn)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R3
