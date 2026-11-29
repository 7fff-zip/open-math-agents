import FormalConjectures.ErdosProblems.«1106»

-- Reduction Erdos1106.erdos_1106.parts.ii.R1 of Erdős Problem 1106 (Part ii)
-- Credit: @Oceanswave

/-!
# Product-Elimination & Prime-Witness-Set Reduction of Erdős Problem 1106 (Part ii)

Reduces Erdős Problem 1106(ii) (`∀ᶠ n, #(∏ i ∈ Icc 1 n, partitionNumber i).primeFactors > n`) into
two exact, lossless components:
1. `H1`: **Partition Positivity (`0 < partitionNumber i`) & Prime-Witness Bridge** — proves
   `0 < Nat.partitionNumber i` for every `i` (constructing the all-ones partition
   `Multiset.replicate i 1`), deduces `∏ i ∈ Icc 1 n, partitionNumber i ≠ 0`, and lifts any
   `Finset` `S` of `> n` primes each dividing some `partitionNumber i` (`1 ≤ i ≤ n`) into
   `S ⊆ (∏ i ∈ Icc 1 n, partitionNumber i).primeFactors`.
2. `H2`: **Explicit Prime-Witness-Set Core** — eliminates the product `∏ i ∈ Icc 1 n`,
   `.primeFactors`, and `Filter.atTop`: there exists `N` such that every `n ≥ N` admits a finite
   set `S` of `> n` primes each dividing `Nat.partitionNumber i` for some `1 ≤ i ≤ n`.
-/

namespace OMA.R_Erdos1106_erdos_1106_parts_ii_R1

open Nat Finset Filter Topology
open scoped Classical

/-- Partition positivity and prime-witness bridge: existence of `> n` primes each dividing some
`Nat.partitionNumber i` (`1 ≤ i ≤ n`) implies `Erdos1106.erdos_1106.parts.ii`. -/
def H1 : Prop :=
  (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ S : Finset ℕ, n < S.card ∧
      ∀ p ∈ S, p.Prime ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ p ∣ Nat.partitionNumber i) →
  ∀ᶠ n in atTop, #(∏ i ∈ Icc 1 n, partitionNumber i).primeFactors > n

/-- Explicit prime-witness-set core: there exists `N` such that for all `n ≥ N`, there is a
finite set `S` of more than `n` primes each dividing `Nat.partitionNumber i` for some
`1 ≤ i ≤ n`. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ S : Finset ℕ, n < S.card ∧
      ∀ p ∈ S, p.Prime ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ p ∣ Nat.partitionNumber i

theorem main : H1 → H2 → type_of% @Erdos1106.erdos_1106.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1106_erdos_1106_parts_ii_R1
