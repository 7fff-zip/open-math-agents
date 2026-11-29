import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3
import Mathlib

/-!
# Exact 2-adic valuation conservation and chain-head budget (`Erdos1052.R2.H2.R3.H2.R3.H1.R4`)

`OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3.H1` asks, for a fixed odd powerful core `c`, for a
uniform bound `K` on the number of high-jump chain heads in any balanced completion `(2^a * c, S)`.

Taking 2-adic valuations of `u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p)` yields the exact
2-adic conservation law `u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1`. Because
every chain head `q` satisfies `32 ∣ 1 + q`, it contributes at least `5` to the sum, forcing
`5 * Heads.card + u.factorization 2 ≤ a + 1`. This is `H1`; `H2` carries both invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R4

open Finset
open scoped BigOperators

/-- Exact 2-adic valuation conservation and chain-head budget `5 * Heads.card + u.factorization 2 ≤ a + 1`
for balanced simple-prime completions `(2^a * c, S)`. -/
def H1 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    let Heads := S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧
      ¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q)
    S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
      5 * Heads.card + u.factorization 2 ≤ a + 1

/-- Uniform chain-head count bound carrying exact 2-adic valuation conservation and the
chain-head 2-adic budget `5 * Heads.card + u.factorization 2 ≤ a + 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let Heads := S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧
        ¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      5 * Heads.card + u.factorization 2 ≤ a + 1 →
      Heads.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨K, hK⟩ := h2 c hc hpow
  refine ⟨K, ?_⟩
  intro a S b u ha hcard hsub hS hbal
  obtain ⟨hcons, hHbud⟩ := h1 c a S hc ha hsub hS hbal
  exact hK a S ha hcard hsub hS hbal hcons hHbud

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R4
