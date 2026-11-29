import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2
import Mathlib

/-!
# Evenness and the factor `2 ^ a + 1` as premises (`Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2.H3.R1`)

`H1` is a lemma about every unitary perfect number `n`, with `a = padicValNat 2 n`: `n` is even
(`0 < a`), and `2 ^ a + 1` divides the odd part `n / 2 ^ a`. Both follow from the balance equation
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`: an odd `n` would make the product
divisible by `2 ^ (number of prime factors)`, and for even `n` the odd factor `1 + 2 ^ a` divides
`2 ^ (a + 1) * (n / 2 ^ a)`.

`H2` is the step `R2.H1.R1.H2.R1.H1.R2.H3` with these two facts as additional premises on `n`.
`main` discharges the premises from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2_H3_R1

open Finset
open scoped BigOperators

/-- Every unitary perfect number is even and `2 ^ a + 1` divides its odd part. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

/-- The step with evenness and the divisibility as premises. -/
def H2 : Prop :=
  (∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
      Nat.gcd c (∏ p ∈ S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c),
        ordCompl[2] (p + 1)) ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2.H3 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2.H3
  intro hq0 hq1
  obtain ⟨B, hB⟩ := h2 hq0 hq1
  exact ⟨B, fun n hn => hB n hn (h1 n hn).1 (h1 n hn).2⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R2_H3_R1
