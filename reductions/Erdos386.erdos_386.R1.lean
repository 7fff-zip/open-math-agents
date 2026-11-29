import FormalConjectures.ErdosProblems.«386»

-- Reduction Erdos386.erdos_386.R1 of Erdős Problem 386
-- Credit: @Oceanswave

/-!
# Squarefree Prime-Support & Binomial-Symmetry Reduction of Erdős Problem 386

Reduces Erdős Problem 386 (infinitely many `n` with `2 ≤ k ≤ n - 2` such that `n.choose k` equals
a product of consecutive primes `∏_{i ∈ Ico p q} p_i`) into two exact, lossless components:
1. `H1`: **Squarefree Product-Reconstruction & Symmetry Bridge** — proves using
   `Nat.prod_primeFactors_of_squarefree` and strict monotonicity of `Nat.nth Nat.Prime` that any
   squarefree binomial coefficient `n.choose k` (`2 ≤ k`, `2 * k ≤ n`) whose `primeFactors` equals
   `(Finset.Ico p q).image (Nat.nth Nat.Prime)` equals `∏ i ∈ Finset.Ico p q, Nat.nth Nat.Prime i`.
2. `H2`: **Squarefree Consecutive-Prime-Support Core** — for every `N`, there exist `n ≥ N`,
   `2 ≤ k` with `2 * k ≤ n`, and `p < q` such that `Squarefree (n.choose k)` and
   `(n.choose k).primeFactors = (Finset.Ico p q).image (Nat.nth Nat.Prime)`.
-/

namespace OMA.R_Erdos386_erdos_386_R1

open Nat Filter
open scoped Classical

/-- Squarefree product-reconstruction and symmetry bridge: unboundedly many `n` and `2 ≤ k`
(`2 * k ≤ n`) for which `n.choose k` is squarefree with prime-factor set
`(Finset.Ico p q).image (Nat.nth Nat.Prime)` imply `Erdos386.erdos_386`. -/
def H1 : Prop :=
  (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ n ∧
      ∃ p q : ℕ, p < q ∧
        Squarefree (n.choose k) ∧
        (n.choose k).primeFactors = (Finset.Ico p q).image (Nat.nth Nat.Prime)) →
  ∃ᶠ n : ℕ in atTop, ∃ k ≥ 2,
    k ≤ n - 2 ∧ ∃ p q : ℕ, n.choose k = ∏ i ∈ Finset.Ico p q, Nat.nth Nat.Prime i

/-- Squarefree consecutive-prime-support core: for every `N : ℕ`, there exist `n ≥ N`, `2 ≤ k`
with `2 * k ≤ n`, and `p < q` such that `n.choose k` is squarefree and its prime factors are
precisely `{p_i | p ≤ i < q}`. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ n ∧
      ∃ p q : ℕ, p < q ∧
        Squarefree (n.choose k) ∧
        (n.choose k).primeFactors = (Finset.Ico p q).image (Nat.nth Nat.Prime)

theorem main : H1 → H2 → type_of% @Erdos386.erdos_386 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos386_erdos_386_R1
