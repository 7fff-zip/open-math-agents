import FormalConjectures.ErdosProblems.«365»

-- Reduction Erdos365.erdos_365.parts.ii.R1 of Erdős Problem 365 (Part ii)
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Dyadic `Finset` Reduction of Erdős Problem 365 (Part ii)

Reduces Erdős Problem 365(ii) (`#{0 < n ≤ x | Powerful n ∧ Powerful (n + 1)} ≤ C * (log x)^k`)
into two exact, lossless components:
1. `H1`: **Monotone Dyadic-Scale, `Set.ncard`-to-`Finset.card` & Log-Bridge** — equates the set
   cardinality with `((Finset.Icc 1 x).filter ...).card`, bounds `x` by `2 ^ (Nat.log 2 x + 1)`,
   and lifts a pure-`ℕ` dyadic bound `count(2 ^ m) ≤ m ^ k` to `count(x) ≤ C * (Real.log x) ^ k`
   with `C = (2 / Real.log 2) ^ k`.
2. `H2`: **Pure-`ℕ` Dyadic Consecutive-Powerful Count Core** — eliminates `ℝ`, `C`, `Real.log`,
   `Set.ncard`, and `Filter.atTop`: there exist `k, M : ℕ` such that for every `m ≥ M`, the number
   of consecutive powerful pairs `(n, n + 1)` with `1 ≤ n ≤ 2 ^ m` is at most `m ^ k`.
-/

namespace OMA.R_Erdos365_erdos_365_parts_ii_R1

open Filter
open scoped Classical

/-- Monotone dyadic-scale, `Set.ncard`-to-`Finset.card`, and log bridge: a pure-`ℕ` polynomial-in-`m`
bound on consecutive powerful pairs up to `2 ^ m` implies `Erdos365.erdos_365.parts.ii`. -/
def H1 : Prop :=
  (∃ k M : ℕ, ∀ m : ℕ, M ≤ m →
    ((Finset.Icc 1 (2 ^ m)).filter (fun n => Nat.Powerful n ∧ Nat.Powerful (n + 1))).card ≤
      m ^ k) →
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ x : ℕ in Filter.atTop,
    ({n : ℕ | 0 < n ∧ n ≤ x ∧ Nat.Powerful n ∧ Nat.Powerful (n + 1)}.ncard : ℝ) ≤
      C * (Real.log x) ^ k

/-- Pure-`ℕ` dyadic consecutive-powerful count core: there exist `k, M : ℕ` such that for all
`m ≥ M`, the number of `1 ≤ n ≤ 2 ^ m` with both `n` and `n + 1` powerful is at most `m ^ k`. -/
def H2 : Prop :=
  ∃ k M : ℕ, ∀ m : ℕ, M ≤ m →
    ((Finset.Icc 1 (2 ^ m)).filter (fun n => Nat.Powerful n ∧ Nat.Powerful (n + 1))).card ≤
      m ^ k

theorem main : H1 → H2 → type_of% @Erdos365.erdos_365.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos365_erdos_365_parts_ii_R1
