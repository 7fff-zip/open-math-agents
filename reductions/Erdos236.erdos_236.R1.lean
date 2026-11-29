import FormalConjectures.ErdosProblems.«236»

-- Reduction Erdos236.erdos_236.R1 of Erdős Problem 236
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` `Finset` & `Nat.log 2` Reduction of Erdős Problem 236

Reduces Erdős Problem 236 (`Erdos236.f n = o(Real.log n)`, where `f n` counts representations
`n = p + 2 ^ k` with `p` prime) into two exact, lossless components:
1. `H1`: **Pure-`ℕ` `Finset`/`Nat.log 2` Equivalence & Little-o Bridge** — bridges `List.range` and
   `Nat.log2 n` to `Finset.range (Nat.log 2 n + 1)`, eliminates truncated `ℕ`-subtraction
   `Nat.Prime (n - 2 ^ k)` via `∃ p, p.Prime ∧ p + 2 ^ k = n`, and lifts the pure-`ℕ` ratio bound
   `∀ K ≥ 1, ∃ N, ∀ n ≥ N, K * card ≤ Nat.log 2 n` to `(f n : ℝ) =o[atTop] Real.log`.
2. `H2`: **Pure-`ℕ` Prime-Plus-Power-of-Two Density Core** — eliminates `ℝ`, `Real.log`, `List`,
   `Nat.log2`, `ℕ`-subtraction, and `Asymptotics.IsLittleO`: for every `K ≥ 1`, eventually
   `K * ((Finset.range (Nat.log 2 n + 1)).filter (fun k => ∃ p, p.Prime ∧ p + 2 ^ k = n)).card ≤ Nat.log 2 n`.
-/

namespace OMA.R_Erdos236_erdos_236_R1

open Filter Asymptotics
open scoped Classical

/-- Pure-`ℕ` `Finset`/`Nat.log 2` equivalence and little-o bridge: pure-`ℕ` sublinear bounds on
representations `p + 2 ^ k = n` relative to `Nat.log 2 n` imply `Erdos236.erdos_236`. -/
def H1 : Prop :=
  (∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    K * ((Finset.range (Nat.log 2 n + 1)).filter
      (fun k => ∃ p : ℕ, p.Prime ∧ p + 2 ^ k = n)).card ≤ Nat.log 2 n) →
  (fun n : ℕ => (Erdos236.f n : ℝ)) =o[atTop] (fun n : ℕ => Real.log (n : ℝ))

/-- Pure-`ℕ` prime-plus-power-of-two density core: for every `K ≥ 1`, for all sufficiently large
`n`, the number of `k ≤ Nat.log 2 n` with `n = p + 2 ^ k` (`p` prime) satisfies
`K * card ≤ Nat.log 2 n`. -/
def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    K * ((Finset.range (Nat.log 2 n + 1)).filter
      (fun k => ∃ p : ℕ, p.Prime ∧ p + 2 ^ k = n)).card ≤ Nat.log 2 n

theorem main : H1 → H2 → type_of% @Erdos236.erdos_236 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos236_erdos_236_R1
