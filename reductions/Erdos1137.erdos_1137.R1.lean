import FormalConjectures.ErdosProblems.«1137»

-- Reduction Erdos1137.erdos_1137.R1 of Erdős Problem 1137
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` `Finset.sup`-Elimination Reduction of Erdős Problem 1137

Reduces Erdős Problem 1137 (`max_{n < x} (d_n d_{n-1}) / (max_{n < x} d_n)^2 → 0`) into two exact,
lossless components:
1. `H1`: **Positivity of `max primeGap`, `Finset.sup`-Elimination & Limit Bridge** — proves
   `0 < (range x).sup primeGap` for `x ≥ 1` (via `primeGap 0 = 1`), lifts an explicit maximizing
   index `m < x` with `∀ n < x, K * (d_n * d_{n-1}) ≤ d_m^2` through `Finset.sup_le` and
   `Finset.le_sup`, and converts pure-`ℕ` ratio bounds into `Tendsto ... atTop (𝓝 0)`.
2. `H2`: **Pure-`ℕ` Consecutive Prime-Gap Product Core** — eliminates both `Finset.sup`s, `ℝ`,
   division, and `Tendsto`: for every `K ≥ 1`, eventually in `x` there exists `m < x` such that
   `K * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2` for all `n < x`.
-/

namespace OMA.R_Erdos1137_erdos_1137_R1

open Filter Finset
open scoped Topology Classical

/-- Positivity of `max primeGap`, `Finset.sup`-elimination, and limit bridge: pure-`ℕ` bounds
comparing `primeGap n * primeGap (n - 1)` against `(primeGap m) ^ 2` imply `Erdos1137.erdos_1137`. -/
def H1 : Prop :=
  (∀ K : ℕ, 1 ≤ K → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      K * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2) →
  Tendsto (fun x =>
    (((range x).sup (fun n => (primeGap n) * (primeGap (n - 1))) : ℕ) : ℝ) /
    (((range x).sup primeGap : ℕ) : ℝ) ^ 2) atTop (𝓝 0)

/-- Pure-`ℕ` consecutive prime-gap product core: for every `K ≥ 1`, for all sufficiently large `x`,
there exists `m < x` such that `K * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2` for all
`n < x`. -/
def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      K * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2

theorem main : H1 → H2 → type_of% @Erdos1137.erdos_1137 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1137_erdos_1137_R1
