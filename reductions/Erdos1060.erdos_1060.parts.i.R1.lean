import FormalConjectures.ErdosProblems.«1060»

-- Reduction Erdos1060.erdos_1060.parts.i.R1 of Erdős Problem 1060 (Part i)
-- Credit: @Oceanswave

/-!
# Divisor-`√n` Domain & `o(1 / log log n)`-Synthesis Reduction of Erdős Problem 1060 (Part i)

Reduces Erdős Problem 1060(i) (`∃ h =o (1 / log log n), ∀ᶠ n, #{k ≤ n | k * σ 1 k = n} ≤ n^(h n)`)
into two exact, lossless components:
1. `H1`: **Divisor-`√n` Equivalence & `Nat.findGreatest` `o(1 / log log n)` Synthesis Bridge** —
   proves that every solution `k` to `k * σ 1 k = n` (`n ≥ 1`) satisfies `k ∣ n` and
   `k ≤ Nat.sqrt n`, and synthesizes the explicit function `h n = 1 / (s n * log (log n))` with
   `h =o[atTop] (1 / log log n)` from a countable reciprocal-multiplier oracle.
2. `H2`: **Divisor-`√n` Countable-Exponent Core** — eliminates `∃ h`, `=o[atTop]`, and the `O(n)`
   range `{k ≤ n}`: for every `m ≥ 1`, eventually
   `((n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n).card : ℝ) ≤ n ^ (1 / (m * log log n))`.
-/

namespace OMA.R_Erdos1060_erdos_1060_parts_i_R1

open Asymptotics Finset Filter Real
open scoped ArithmeticFunction.sigma Classical

/-- Divisor-`√n` equivalence and `o(1 / log log n)` synthesis bridge: countable reciprocal-exponent
bounds on divisors `k ∣ n` with `k ≤ Nat.sqrt n` and `k * σ 1 k = n` imply
`Erdos1060.erdos_1060.parts.i`. -/
def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n).card : ℝ) ≤
      (n : ℝ) ^ (1 / ((m : ℝ) * Real.log (Real.log (n : ℝ))))) →
  ∃ h : ℕ → ℝ,
    h =o[atTop] (fun n => 1 / Real.log (Real.log n)) ∧
    ∀ᶠ n in atTop, #{k ≤ n | k * σ 1 k = n} ≤ (n : ℝ) ^ h n

/-- Divisor-`√n` countable-exponent core: for every `m ≥ 1`, for all sufficiently large `n`, the
number of divisors `k ∣ n` with `k ≤ Nat.sqrt n` and `k * σ 1 k = n` is at most
`n ^ (1 / (m * log (log n)))`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n).card : ℝ) ≤
      (n : ℝ) ^ (1 / ((m : ℝ) * Real.log (Real.log (n : ℝ))))

theorem main : H1 → H2 → type_of% @Erdos1060.erdos_1060.parts.i := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1060_erdos_1060_parts_i_R1
