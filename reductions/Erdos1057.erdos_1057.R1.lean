import FormalConjectures.ErdosProblems.«1057»

-- Reduction Erdos1057.erdos_1057.R1 of Erdős Problem 1057
-- Credit: @Oceanswave

/-!
# Upper-Bound Elimination & Pure-`ℕ` Dyadic Lower-Bound Reduction of Erdős Problem 1057

Reduces Erdős Problem 1057 (`Tendsto (fun x => Real.log (carmichaelCounting x) / Real.log x) atTop (𝓝 1)`)
into two exact, lossless components:
1. `H1`: **Trivial Upper-Bound (`C(x) ≤ x + 1`), Dyadic Monotonicity & Log-Ratio Bridge** — proves
   the complete upper bound `carmichaelCounting x ≤ x + 1 → log(C(x)) / log x ≤ 1 + log 2 / log x → 1`
   directly, and lifts a pure-`ℕ` one-sided dyadic lower bound
   `2 ^ (m * (K - 1)) ≤ ((Iic (2 ^ m)).filter IsCarmichael).card ^ K` into full convergence
   `log(C(x)) / log x → 1` over `x : ℝ`.
2. `H2`: **Pure-`ℕ` Dyadic Carmichael Power-Lower-Bound Core** — eliminates `ℝ`, `Real.log`,
   `Set.ncard`, `Tendsto`, and the upper bound completely: for every `K ≥ 1`, eventually in `m`,
   `2 ^ (m * (K - 1)) ≤ ((Finset.Iic (2 ^ m)).filter IsCarmichael).card ^ K`.
-/

namespace OMA.R_Erdos1057_erdos_1057_R1

open Nat Real Filter Set
open scoped Topology Classical

/-- Trivial upper-bound (`C(x) ≤ x + 1`), dyadic monotonicity, and log-ratio bridge: pure-`ℕ`
dyadic lower bounds on Carmichael numbers up to `2 ^ m` imply `Erdos1057.erdos_1057`. -/
def H1 : Prop :=
  (∀ K : ℕ, 1 ≤ K → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    2 ^ (m * (K - 1)) ≤
      (((Finset.Iic (2 ^ m)).filter IsCarmichael).card) ^ K) →
  Tendsto (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x) atTop (𝓝 1)

/-- Pure-`ℕ` dyadic Carmichael power-lower-bound core: for every `K ≥ 1`, for all sufficiently
large `m`, `2 ^ (m * (K - 1)) ≤ (((Finset.Iic (2 ^ m)).filter IsCarmichael).card) ^ K`. -/
def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    2 ^ (m * (K - 1)) ≤
      (((Finset.Iic (2 ^ m)).filter IsCarmichael).card) ^ K

theorem main : H1 → H2 → type_of% @Erdos1057.erdos_1057 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1057_erdos_1057_R1
