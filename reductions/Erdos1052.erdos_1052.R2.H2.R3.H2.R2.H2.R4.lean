import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2
import Mathlib

/-!
# Exact 2-adic valuation conservation and high-set budget for exceptional internal jumps (`Erdos1052.R2.H2.R3.H2.R2.H2.R4`)

`OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2.H2` asks, for a fixed odd powerful core `c`, for a
uniform bound `K` on the number of internal high jumps `q ∈ E` with `d q ∈ E` and
`¬ 5 ∣ (1 + q).factorization 2`.

Taking 2-adic valuations of `u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p)` yields the exact
2-adic conservation law `u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1`, and since
each `q ∈ E` satisfies `32 ∣ 1 + q`, we obtain `5 * E.card + u.factorization 2 ≤ a + 1`.
This is `H1`; `H2` is the exceptional internal-jump bound carrying both invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4

open Finset
open scoped BigOperators

/-- Exact 2-adic valuation conservation and high-set budget `5 * E.card + u.factorization 2 ≤ a + 1`
for balanced simple-prime completions `(2^a * c, S)`. -/
def H1 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    let d := fun q : ℕ => ordCompl[2] (1 + q)
    let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
    S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
      5 * E.card + u.factorization 2 ≤ a + 1

/-- Uniform exceptional internal-jump bound carrying exact 2-adic valuation conservation and the
high-set 2-adic budget `5 * E.card + u.factorization 2 ≤ a + 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1 + q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      5 * E.card + u.factorization 2 ≤ a + 1 →
      (E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1 + q).factorization 2)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨K, hK⟩ := h2 c hc hpow
  refine ⟨K, ?_⟩
  intro a S b u d E ha hcard hsub hS hbal
  obtain ⟨hcons, hEbud⟩ := h1 c a S hc ha hsub hS hbal
  exact hK a S ha hcard hsub hS hbal hcons hEbud

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4
