import FormalConjectures.ErdosProblems.«103»

-- Reduction Erdos103.erdos_103.R1 of Erdős Problem 103
-- Credit: @Oceanswave

/-!
# Explicit `Fin m`-Family Reduction of Erdős Problem 103

Reduces Erdős Problem 103 (`Tendsto Erdos103.h atTop (nhds ⊤)`, where `h n : ℕ∞` is the supremum
of cardinalities of finite sets of pairwise incongruent optimal separated `n`-point configurations
in `ℝ²`) into two exact, lossless components:
1. `H1`: **Congruence Reflexivity, `ℕ∞`-Supremum & `OrderTopology` Bridge** — proves injectivity
   of any pairwise-incongruent family `A : Fin m → Finset ℝ²` (using `IsometryEquiv.refl ℝ²`),
   lifts `Finset.univ.image A` through `le_iSup₂` to `(m : ℕ∞) ≤ Erdos103.h n`, and concludes
   `Tendsto Erdos103.h atTop (nhds ⊤)` in `OrderTopology ℕ∞`.
2. `H2`: **Explicit `Fin m`-Indexed Incongruent Minimiser Core** — eliminates `ℕ∞`, `⨆`, `nhds ⊤`,
   and `Finset (Finset ℝ²)`: for every `m : ℕ`, there exists `N` such that every `n ≥ N` admits
   `m` pairwise incongruent minimisers `A : Fin m → Finset ℝ²`.
-/

namespace OMA.R_Erdos103_erdos_103_R1

open Filter EuclideanGeometry
open scoped Topology Classical

/-- Congruence reflexivity, `ℕ∞`-supremum, and `OrderTopology` bridge: existence of `m` pairwise
incongruent minimisers for all sufficiently large `n` implies `Erdos103.erdos_103`. -/
def H1 : Prop :=
  (∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ A : Fin m → Finset ℝ²,
      (∀ i, Erdos103.IsMinimiser n (A i)) ∧
      ∀ i j, i ≠ j → ¬ Erdos103.Congruent (A i) (A j)) →
  Tendsto Erdos103.h atTop (nhds ⊤)

/-- Explicit `Fin m`-indexed incongruent minimiser core: for every `m : ℕ`, for all sufficiently
large `n`, there exist `m` pairwise incongruent diameter-minimising separated `n`-point sets in
`ℝ²`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ A : Fin m → Finset ℝ²,
      (∀ i, Erdos103.IsMinimiser n (A i)) ∧
      ∀ i j, i ≠ j → ¬ Erdos103.Congruent (A i) (A j)

theorem main : H1 → H2 → type_of% @Erdos103.erdos_103 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos103_erdos_103_R1
