import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1
import Mathlib

/-!
# Evenness and the factor `2 ^ a + 1` as premises (`Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R1.H3.R2`)

`H1` is a lemma about every unitary perfect number `n`, with `a = padicValNat 2 n`: `n` is even
(`0 < a`), and `2 ^ a + 1` divides the odd part `n / 2 ^ a`. Both follow from the balance equation
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`: an odd `n` would make the product
divisible by `2 ^ (number of prime factors)`, and for even `n` the odd factor `1 + 2 ^ a` divides
`2 ^ (a + 1) * (n / 2 ^ a)`.

`H2` is the step `R2.H1.R1.H1.R3.H2.R1.H3` with these two facts as additional premises on `n`.
`main` discharges the premises from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R2

/-- Every unitary perfect number is even and `2 ^ a + 1` divides its odd part. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

/-- The step with evenness and the divisibility as premises. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let z := 2 ^ n.factorization 2 + 1
    let Q := ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)
    4 ≤ S.card → 3 ≤ n.factorization 2 → S.card + R.card ≤ n.factorization 2 + 1 →
    z ∣ n / 2 ^ n.factorization 2 →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    (∏ p ∈ z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q), p) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1.H3 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1.H3
  obtain ⟨B, hB⟩ := h2
  exact ⟨B, fun n hn => hB n hn (h1 n hn).1 (h1 n hn).2⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R1_H3_R2
