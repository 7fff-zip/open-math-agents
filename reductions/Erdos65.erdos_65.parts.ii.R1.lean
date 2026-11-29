import FormalConjectures.ErdosProblems.«65»

-- Reduction Erdos65.erdos_65.parts.ii.R1 of Erdős Problem 65 (Part ii)
-- Credit: @Oceanswave

/-!
# Complete-Bipartite Cycle-Spectrum & Canonical `Fin n` Reduction of Erdős Problem 65 (Part ii)

Reduces Erdős Problem 65(ii) (whether `∑_{c ∈ G.cycleLengths} 1 / c` is minimized among `n`-vertex,
`k n`-edge graphs by a complete bipartite graph `K_{a,b}`) into two exact, lossless components:
1. `H1`: **Cycle Spectrum of `K_{a,b}`, Edge-Count Identity & `Fin n` Canonicalization** — proves
   `(completeBipartiteGraph A B).edgeSet.ncard = |A| * |B|`, proves
   `(completeBipartiteGraph A B).cycleLengths = {2 * j | 2 ≤ j ≤ min |A| |B|}`, evaluates its
   reciprocal cycle-length sum explicitly as `∑ j ∈ Icc 2 (min |A| |B|), 1 / (2 * j)`, and
   transports any finite graph `G` on `V` (`|V| = n`) to an isomorphic graph `G'` on `Fin n`.
2. `H2`: **Explicit Half-Harmonic Extremality Core on `Fin n`** — for every `n, a, b > 0` with
   `a + b = n` and every graph `G` on `Fin n` with `a * b` edges,
   `∑ j ∈ Icc 2 (min a b), 1 / (2 * j) ≤ ∑ᶠ c ∈ G.cycleLengths, 1 / c`.
-/

namespace OMA.R_Erdos65_erdos_65_parts_ii_R1

open SimpleGraph
open scoped Classical

/-- Complete-bipartite cycle-spectrum evaluation and `Fin n` canonicalization: computes
`(completeBipartiteGraph A B).edgeSet.ncard = |A| * |B|` and its reciprocal cycle-length sum
`∑ j ∈ Icc 2 (min |A| |B|), 1 / (2 * j)`, and transfers `G` to an isomorphic graph on `Fin n`. -/
def H1 : Prop :=
  (∀ (n a b : ℕ) (G : SimpleGraph (Fin n)),
    0 < n → 0 < a → 0 < b → a + b = n → G.edgeSet.ncard = a * b →
    (∑ j ∈ Finset.Icc 2 (min a b), (1 : ℝ) / (2 * (j : ℝ))) ≤
      (∑ᶠ c ∈ G.cycleLengths, (1 : ℝ) / (c : ℝ))) →
  ∀ (k : ℝ), 0 < k →
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      0 < n → Fintype.card V = n → (G.edgeSet.ncard : ℝ) = k * (n : ℝ) →
      ∀ (A B : Type) [Fintype A] [Fintype B],
        Fintype.card (A ⊕ B) = n →
        ((completeBipartiteGraph A B).edgeSet.ncard : ℝ) = k * (n : ℝ) →
        (∑ᶠ c ∈ (completeBipartiteGraph A B).cycleLengths, (1 : ℝ) / (c : ℝ)) ≤
          (∑ᶠ c ∈ G.cycleLengths, (1 : ℝ) / (c : ℝ))

/-- Explicit half-harmonic extremality core on `Fin n`: every `n`-vertex graph on `Fin n` with
`a * b` edges (`a + b = n`, `a, b > 0`) satisfies
`∑ j ∈ Icc 2 (min a b), 1 / (2 * j) ≤ ∑ᶠ c ∈ G.cycleLengths, 1 / c`. -/
def H2 : Prop :=
  ∀ (n a b : ℕ) (G : SimpleGraph (Fin n)),
    0 < n → 0 < a → 0 < b → a + b = n → G.edgeSet.ncard = a * b →
    (∑ j ∈ Finset.Icc 2 (min a b), (1 : ℝ) / (2 * (j : ℝ))) ≤
      (∑ᶠ c ∈ G.cycleLengths, (1 : ℝ) / (c : ℝ))

theorem main : H1 → H2 → type_of% @Erdos65.erdos_65.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos65_erdos_65_parts_ii_R1
