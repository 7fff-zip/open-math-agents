import FormalConjectures.ErdosProblems.«75»

-- Reduction Erdos75.erdos_75.R1 of Erdős Problem 75
-- Credit: @Oceanswave

/-!
# Finite Vertex-Subset & Rational-Precision Reduction of Erdős Problem 75

Reduces Erdős Problem 75 (existence of a graph of order and chromatic number `ℵ_1` whose large
finite subgraphs all have independent sets of size `> n^(1 - ε)`) into two exact, lossless
components:
1. `H1`: **Subgraph-to-`Finset` & `1 / k` Precision Bridge** — converts arbitrary `G.Subgraph`
   instances of finite `ncard = n ≥ 1` into `S : Finset V` with `S.card = n`, and lifts discrete
   exponents `1 - 1 / k` (`k ≥ 1`) to every real `ε > 0`.
2. `H2`: **Discrete `Finset` Independent-Set Core** — existence of `G` with `chromaticCardinal = ℵ_1`
   and `#V = ℵ_1` such that for every `k ≥ 1`, eventually in `n`, every `n`-element `S : Finset V`
   contains an independent subset `I ⊆ S` with `I.card > n ^ (1 - 1 / k)`.
-/

namespace OMA.R_Erdos75_erdos_75_R1

open Cardinal Filter
open scoped Classical

/-- Subgraph-to-`Finset` and `1 / k` precision bridge: independent-set lower bounds `n ^ (1 - 1 / k)`
on all `n`-element `Finset V` subsets imply `Erdos75.erdos_75`. -/
def H1 : Prop :=
  (∃ (V : Type) (G : SimpleGraph V),
    G.chromaticCardinal = ℵ_ 1 ∧
    #V = ℵ_ 1 ∧
    ∀ k : ℕ, 1 ≤ k →
      ∀ᶠ n : ℕ in atTop, ∀ S : Finset V,
        S.card = n →
        ∃ I : Finset V,
          I ⊆ S ∧
          G.IsIndepSet (I : Set V) ∧
          (I.card : ℝ) > (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) →
  ∃ (V : Type) (G : SimpleGraph V),
    G.chromaticCardinal = ℵ_ 1 ∧
    #V = ℵ_ 1 ∧
    ∀ ε > (0 : ℝ),
      ∀ᶠ n : ℕ in atTop, ∀ H : G.Subgraph,
        H.verts.ncard = n →
        ∃ I : Finset V,
          (I : Set V) ⊆ H.verts ∧
          G.IsIndepSet (I : Set V) ∧
          (I.card : ℝ) > (n : ℝ) ^ (1 - ε)

/-- Discrete `Finset` independent-set core for Erdős Problem 75: existence of `G` of order and
chromatic number `ℵ_1` such that for every `k ≥ 1`, eventually every `n`-element vertex subset
`S : Finset V` contains an independent subset `I ⊆ S` of size `> n ^ (1 - 1 / k)`. -/
def H2 : Prop :=
  ∃ (V : Type) (G : SimpleGraph V),
    G.chromaticCardinal = ℵ_ 1 ∧
    #V = ℵ_ 1 ∧
    ∀ k : ℕ, 1 ≤ k →
      ∀ᶠ n : ℕ in atTop, ∀ S : Finset V,
        S.card = n →
        ∃ I : Finset V,
          I ⊆ S ∧
          G.IsIndepSet (I : Set V) ∧
          (I.card : ℝ) > (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))

theorem main : H1 → H2 → type_of% @Erdos75.erdos_75 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos75_erdos_75_R1
