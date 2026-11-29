import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3
import Mathlib

/-!
# Exact 2-adic valuation conservation for Mersenne-descendant trees (`Erdos1052.R2.H2.R3.H1.R3.H2.R4`)

`OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.H2` asks, for a fixed odd powerful core `c`, for a
uniform bound `K` on the number of Mersenne primes `q ∈ S` reachable from a seed prime `r ∣ 2^a + 1`
in any balanced completion `(2^a * c, S)`.

Taking 2-adic valuations of `u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p)` (where `b = 2^a * c`
and `c` and all `p ∈ S` are odd) yields the exact 2-adic conservation law
`u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1` and hence `S.card ≤ a + 1`.
This conservation law is `H1`; `H2` is the descendant-count bound carrying it as a hypothesis.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R4

open Finset
open scoped BigOperators Classical

/-- Exact 2-adic valuation conservation and support-size ceiling `S.card ≤ a + 1` for every
balanced simple-prime completion `(2^a * c, S)`. -/
def H1 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧ S.card ≤ a + 1

/-- Uniform Mersenne-descendant bound under a seed prime `r ∣ 2^a + 1`, equipped with exact
2-adic valuation conservation and `S.card ≤ a + 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      S.card ≤ a + 1 →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      ∀ r ∈ S, r ∣ 2 ^ a + 1 →
        (S.filter (fun q => ordCompl[2] (1 + q) = 1 ∧ reaches r q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨K, hK⟩ := h2 c hc hpow
  refine ⟨K, ?_⟩
  intro a S b u ha hcard hsub hS hbal reaches r hr hrd
  obtain ⟨hcons, hScard⟩ := h1 c a S hc ha hsub hS hbal
  exact hK a S ha hcard hsub hS hbal hcons hScard r hr hrd

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R4
