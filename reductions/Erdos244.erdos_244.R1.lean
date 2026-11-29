import FormalConjectures.ErdosProblems.«244»

-- Reduction Erdos244.erdos_244.R1 of Erdős Problem 244
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Counting-Bound Lower-Density Reduction of Erdős Problem 244

Reduces Erdős Problem 244 (`∀ C > 1, 0 < { p + ⌊C ^ k⌋₊ | (p) (k) (_ : p.Prime) }.lowerDensity`)
into two exact, lossless components:
1. `H1`: **Finset-Counting & `liminf` Lower-Density Bridge** — bridges `Set.partialDensity` of
   `{ p + ⌊C ^ k⌋₊ | p.Prime }` to `Finset.range` filtered cardinality, establishes coboundedness
   via `Set.partialDensity_le_one`, and lifts an eventual linear counting bound
   `N ≤ K * ((Finset.range N).filter ...).card` into `0 < 1 / K ≤ lowerDensity`.
2. `H2`: **Finite-Range Counting Core** — eliminates `Set.lowerDensity`, `Filter.liminf`,
   `Set.partialDensity`, and `Set.ncard` completely: for every `C > 1`, there exist `K ≥ 1` and
   `N0` such that for all `N ≥ N0`,
   `N ≤ K * ((Finset.range N).filter (fun m => ∃ p k : ℕ, p.Prime ∧ p + ⌊C ^ k⌋₊ = m)).card`.
-/

namespace OMA.R_Erdos244_erdos_244_R1

open scoped Classical

/-- Finset-counting and `liminf` lower-density bridge: an eventual linear counting lower bound on
`{m < N | ∃ p k, p.Prime ∧ p + ⌊C ^ k⌋₊ = m}` implies `Erdos244.erdos_244`. -/
def H1 : Prop :=
  (∀ C : ℝ, 1 < C → ∃ K N0 : ℕ, 1 ≤ K ∧ ∀ N : ℕ, N0 ≤ N →
    N ≤ K * ((Finset.range N).filter (fun m : ℕ => ∃ p k : ℕ, p.Prime ∧ p + ⌊C ^ k⌋₊ = m)).card) →
  ∀ C > (1 : ℝ), 0 < { p + ⌊C ^ k⌋₊ | (p) (k) (_ : p.Prime) }.lowerDensity

/-- Finite-range counting core: for every `C > 1`, there exist `K ≥ 1` and `N0` such that for all
`N ≥ N0`, `N ≤ K * ((Finset.range N).filter (fun m => ∃ p k, p.Prime ∧ p + ⌊C ^ k⌋₊ = m)).card`. -/
def H2 : Prop :=
  ∀ C : ℝ, 1 < C → ∃ K N0 : ℕ, 1 ≤ K ∧ ∀ N : ℕ, N0 ≤ N →
    N ≤ K * ((Finset.range N).filter (fun m : ℕ => ∃ p k : ℕ, p.Prime ∧ p + ⌊C ^ k⌋₊ = m)).card

theorem main : H1 → H2 → type_of% @Erdos244.erdos_244 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos244_erdos_244_R1
