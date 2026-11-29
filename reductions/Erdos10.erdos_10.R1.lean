import FormalConjectures.ErdosProblems.«10»

-- Reduction Erdos10.erdos_10.R1 of Erdős Problem 10
-- Credit: @Oceanswave

/-!
# Odd-Integer & Distinct-Powers (`Finset`) Reduction of Erdős Problem 10

Reduces Erdős Problem 10 (`∃ k, ∀ᶠ n, n ∈ sumPrimeAndTwoPows k`, where `sumPrimeAndTwoPows k` uses
a `Multiset` of at most `k` powers of `2`) into two exact, lossless components:
1. `H1`: **Odd-to-All Parity Shift (`k ↦ k + 1`) & `Finset`-to-`Multiset` Bridge** — embeds every
   `Finset` `S` of distinct exponents as a `Multiset` `S.val` of identical cardinality and sum, and
   handles all sufficiently large even integers `m` by writing `m - 1` (odd) as a prime plus at
   most `k` distinct powers of `2` and prepending `2 ^ 0 = 1` (`0 ::ₘ S.val`, card `≤ k + 1`).
2. `H2`: **Odd-Integer Distinct-Powers Core** — eliminates `Multiset`, `Filter.atTop`, and all
   even integers: there exist `k, N : ℕ` such that every odd `n ≥ N` equals `p + ∑ e ∈ S, 2 ^ e`
   for a prime `p` and a `Finset ℕ` `S` with `S.card ≤ k`.
-/

namespace OMA.R_Erdos10_erdos_10_R1

open Filter
open scoped Classical

/-- Odd-to-all parity shift and `Finset`-to-`Multiset` bridge: representing all sufficiently large
odd integers as a prime plus at most `k` distinct powers of `2` implies `Erdos10.erdos_10`. -/
def H1 : Prop :=
  (∃ k N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
    ∃ p : ℕ, p.Prime ∧ ∃ S : Finset ℕ, S.card ≤ k ∧ n = p + ∑ e ∈ S, 2 ^ e) →
  ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, n ∈ Erdos10.sumPrimeAndTwoPows k

/-- Odd-integer distinct-powers core: there exist `k, N : ℕ` such that every odd integer `n ≥ N`
is the sum of a prime `p` and `∑ e ∈ S, 2 ^ e` for a finite set `S` of at most `k` exponents. -/
def H2 : Prop :=
  ∃ k N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
    ∃ p : ℕ, p.Prime ∧ ∃ S : Finset ℕ, S.card ≤ k ∧ n = p + ∑ e ∈ S, 2 ^ e

theorem main : H1 → H2 → type_of% @Erdos10.erdos_10 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos10_erdos_10_R1
