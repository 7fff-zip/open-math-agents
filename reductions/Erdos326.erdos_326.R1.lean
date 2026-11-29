import FormalConjectures.ErdosProblems.«326»

-- Reduction Erdos326.erdos_326.R1 of Erdős Problem 326
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-ℕ single-deletion minimality and Cauchy-completeness reduction of Erdős Problem 326

For a strictly increasing sequence `a : ℕ → ℕ`:
1. `Minimal (fun A => A.IsAsymptoticAddBasisOfOrder 2) (Set.range a)` is equivalent to `Set.range a`
   being an asymptotic order-2 additive basis together with single-element deletion breaking the
   basis property: for every `m` and `M`, some `n ≥ M` has no sum-of-two representation avoiding `m`.
2. Existence of a nonzero limit `c = lim (a n / n^2)` is equivalent (by Cauchy completeness of `ℝ`
   and nonnegativity) to a linear lower bound `n ^ 2 ≤ d * a n` (`d ≥ 1`) together with the
   cleared-denominator pure-`ℕ` Cauchy condition `k * a m * n ^ 2 ≤ k * a n * m ^ 2 + m ^ 2 * n ^ 2`.

This eliminates `Minimal`, `IsAsymptoticAddBasisOfOrder`, `Set.range`, `Tendsto`, `𝓝 c`, `ℝ`, and
`Filter` completely.
-/

namespace OMA.R_Erdos326_erdos_326_R1

open Filter
open scoped Topology

/-- Bridge: single-element deletion minimality and Cauchy completeness of `ℝ` reduce
`Erdos326.erdos_326` to a pure-`ℕ` statement on `a : ℕ → ℕ`. -/
def H1 : Prop :=
  (∃ a : ℕ → ℕ,
    (∀ n : ℕ, a n < a (n + 1)) ∧
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ i j : ℕ, a i + a j = n) ∧
    (∀ m M : ℕ, ∃ n : ℕ, M ≤ n ∧ ∀ i j : ℕ, a i + a j = n → i = m ∨ j = m) ∧
    (∃ d N : ℕ, 1 ≤ d ∧ ∀ n : ℕ, N ≤ n → n ^ 2 ≤ d * a n) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ n : ℕ, N ≤ n →
      k * a m * n ^ 2 ≤ k * a n * m ^ 2 + m ^ 2 * n ^ 2)) →
  ∃ (a : ℕ → ℕ), StrictMono a ∧
    Minimal (fun A : Set ℕ ↦ A.IsAsymptoticAddBasisOfOrder 2) (Set.range a) ∧
    ∃ (c : ℝ), c ≠ 0 ∧ Tendsto (fun n ↦ (a n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 c)

/-- Open core: pure-`ℕ` existence of a strictly increasing minimal asymptotic order-2 basis
`a : ℕ → ℕ` whose normalized sequence `a n / n ^ 2` is Cauchy and bounded below by `1 / d`. -/
def H2 : Prop :=
  ∃ a : ℕ → ℕ,
    (∀ n : ℕ, a n < a (n + 1)) ∧
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ i j : ℕ, a i + a j = n) ∧
    (∀ m M : ℕ, ∃ n : ℕ, M ≤ n ∧ ∀ i j : ℕ, a i + a j = n → i = m ∨ j = m) ∧
    (∃ d N : ℕ, 1 ≤ d ∧ ∀ n : ℕ, N ≤ n → n ^ 2 ≤ d * a n) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ n : ℕ, N ≤ n →
      k * a m * n ^ 2 ≤ k * a n * m ^ 2 + m ^ 2 * n ^ 2)

theorem main : H1 → H2 → type_of% @Erdos326.erdos_326 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos326_erdos_326_R1
