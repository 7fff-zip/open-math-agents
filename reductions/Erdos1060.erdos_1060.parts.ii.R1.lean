import FormalConjectures.ErdosProblems.«1060»

-- Reduction Erdos1060.erdos_1060.parts.ii.R1 of Erdős Problem 1060 (Part ii)
-- Credit: @Oceanswave

/-!
# Divisor-`√n` Domain & Natural-Exponent Reduction of Erdős Problem 1060 (Part ii)

Reduces Erdős Problem 1060(ii) (`∃ C, #{k ≤ n | k * σ 1 k = n} =O[atTop] (log n)^C`) into two
exact, lossless components:
1. `H1`: **Divisor-`√n` Domain Equivalence & Natural-Exponent Big-O Bridge** — proves that for
   every `n ≥ 1`, any solution `k` to `k * σ 1 k = n` satisfies `k ∣ n` and `k ≤ Nat.sqrt n`
   (via `k ≤ σ 1 k` for `k ≥ 1`), giving exact set equality with
   `n.divisors.filter (fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n)`, and lifts an eventual
   natural-power bound `(Real.log n) ^ m` to `=O[atTop] (fun n => (Real.log n) ^ C)`.
2. `H2`: **Divisor-`√n` Polylog-Count Core** — eliminates `=O[atTop]`, real exponent `C`, `rpow`,
   and the `O(n)` scan `{k ≤ n}`: there exists `m : ℕ` such that eventually
   `((n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n).card : ℝ) ≤ (Real.log n) ^ m`.
-/

namespace OMA.R_Erdos1060_erdos_1060_parts_ii_R1

open Asymptotics Finset Filter Real
open scoped ArithmeticFunction.sigma Classical

/-- Divisor-`√n` domain equivalence and natural-exponent Big-O bridge: an eventual `(Real.log n)^m`
bound on divisors `k ∣ n` with `k ≤ Nat.sqrt n` and `k * σ 1 k = n` implies
`Erdos1060.erdos_1060.parts.ii`. -/
def H1 : Prop :=
  (∃ m : ℕ, ∀ᶠ n : ℕ in atTop,
    ((n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n).card : ℝ) ≤
      (Real.log (n : ℝ)) ^ m) →
  ∃ C : ℝ, (fun n => (#{k ≤ n | k * σ 1 k = n} : ℝ)) =O[atTop]
    (fun n => Real.log (n : ℝ) ^ C)

/-- Divisor-`√n` polylog-count core: there exists `m : ℕ` such that for all sufficiently large `n`,
the number of divisors `k ∣ n` with `k ≤ Nat.sqrt n` and `k * σ 1 k = n` is at most `(log n)^m`. -/
def H2 : Prop :=
  ∃ m : ℕ, ∀ᶠ n : ℕ in atTop,
    ((n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n).card : ℝ) ≤
      (Real.log (n : ℝ)) ^ m

theorem main : H1 → H2 → type_of% @Erdos1060.erdos_1060.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1060_erdos_1060_parts_ii_R1
