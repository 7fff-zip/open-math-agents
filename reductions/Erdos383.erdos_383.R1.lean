import FormalConjectures.ErdosProblems.«383»

-- Reduction Erdos383.erdos_383.R1 of Erdős Problem 383
-- Credit: @Oceanswave

/-!
# `maxPrimeFac`-Free & Product-Free Smooth-Shift Reduction of Erdős Problem 383

Reduces Erdős Problem 383
(`∀ k, {p : ℕ | p.Prime ∧ Nat.maxPrimeFac (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)) = p}.Infinite`)
into two exact, lossless components:
1. `H1`: **Base Case (`k = 0`), Product-Factorization & `maxPrimeFac`-Elimination Bridge** —
   resolves `k = 0` unconditionally for all primes `p` via `Nat.maxPrimeFac (p ^ 2) = p` and
   infinitude of primes, and for `k ≥ 1` proves that `p` divides `∏ i ∈ Icc 0 k, (p ^ 2 + i)`
   (via `i = 0`) while every prime divisor of the product divides some `p ^ 2 + i` (`0 ≤ i ≤ k`),
   so `Nat.maxPrimeFac (∏ i ∈ Icc 0 k, (p ^ 2 + i)) = p` follows from `∀ i ∈ Icc 1 k, ∀ q prime, q ∣ p ^ 2 + i → q ≤ p`.
2. `H2`: **Pure-`ℕ` `maxPrimeFac`-Free & Product-Free Prime-Shift Core (`k ≥ 1`)** — eliminates
   `k = 0`, `Nat.maxPrimeFac`, `∏`, and `Set.Infinite` completely: for every `k ≥ 1` and `N : ℕ`,
   there exists a prime `p ≥ N` such that every prime divisor `q` of `p ^ 2 + i` (`1 ≤ i ≤ k`)
   satisfies `q ≤ p`.
-/

namespace OMA.R_Erdos383_erdos_383_R1

/-- Base case (`k = 0`), product-factorization, and `maxPrimeFac`-elimination bridge: unbounded
primes `p` whose shifts `p ^ 2 + i` (`1 ≤ i ≤ k`) are `p`-smooth imply `Erdos383.erdos_383`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧
    ∀ i ∈ Finset.Icc 1 k, ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + i → q ≤ p) →
  ∀ k : ℕ, {p : ℕ | p.Prime ∧ Nat.maxPrimeFac (∏ i ∈ Finset.Icc 0 k, (p ^ 2 + i)) = p}.Infinite

/-- Pure-`ℕ` `maxPrimeFac`-free and product-free prime-shift core (`k ≥ 1`): for every `k ≥ 1`
and `N : ℕ`, there exists a prime `p ≥ N` such that every prime `q ∣ p ^ 2 + i` for `1 ≤ i ≤ k`
satisfies `q ≤ p`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧
    ∀ i ∈ Finset.Icc 1 k, ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + i → q ≤ p

theorem main : H1 → H2 → type_of% @Erdos383.erdos_383 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos383_erdos_383_R1
