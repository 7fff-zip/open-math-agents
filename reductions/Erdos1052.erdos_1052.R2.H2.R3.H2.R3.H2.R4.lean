import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3
import Mathlib

/-!
# Exact 2-adic valuation conservation and chain-length 2-adic budget (`Erdos1052.R2.H2.R3.H2.R3.H2.R4`)

`OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3.H2` asks, for a fixed odd powerful core `c`, for a
uniform upper bound `L` on the length of any high-jump shift chain `f 0, …, f L ∈ S` satisfying
`32 ∣ 1 + f i` and `ordCompl[2] (1 + f i) = f (i + 1)` for all `i < L`.

Every step of such a chain strictly decreases (`f (i + 1) < f i`), so `f 0, …, f (L - 1)` are `L`
distinct elements of `S`, each contributing at least `5` to `∑ p ∈ S, (1 + p).factorization 2`.
Combined with exact 2-adic valuation conservation `u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1`,
this forces `5 * L + u.factorization 2 ≤ a + 1`. This is `H1`; `H2` is the high-jump chain
impossibility carrying exact 2-adic valuation conservation and `5 * L + u.factorization 2 ≤ a + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4

open Finset
open scoped BigOperators

/-- Exact 2-adic valuation conservation and chain-length 2-adic budget
`5 * L + u.factorization 2 ≤ a + 1` along any high-jump chain `f 0, …, f L ∈ S`. -/
def H1 : Prop :=
  ∀ (c a L : ℕ) (S : Finset ℕ) (f : ℕ → ℕ), Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    (∀ i ≤ L, f i ∈ S) →
    (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
    u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
      5 * L + u.factorization 2 ≤ a + 1

/-- Uniform high-jump shift chain length impossibility carrying exact 2-adic valuation
conservation and the linear 2-adic budget `5 * L + u.factorization 2 ≤ a + 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      5 * L + u.factorization 2 ≤ a + 1 → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨L, hL⟩ := h2 c hc hpow
  refine ⟨L, ?_⟩
  intro a S b u ha hcard hsub hS hbal f hfS hchain
  obtain ⟨hcons, hLbud⟩ := h1 c a L S f hc ha hsub hS hbal hfS hchain
  exact hL a S ha hcard hsub hS hbal f hfS hchain hcons hLbud

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4
