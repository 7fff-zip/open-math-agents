import FormalConjectures.ErdosProblems.«852»

-- Reduction Erdos852.erdos_852.parts.i.R1 of Erdős Problem 852 — i
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-ℕ binary-logarithm distinct prime-gap reduction of Erdős Problem 852 (i)

Replacing the real threshold `x : ℝ` by `X = ⌊x⌋₊ : ℕ`, replacing `c > 0` by `1 / (k + 1)`
(`k ≥ 1`), bounding `Real.log x ≤ 2 * Nat.log 2 X`, and unpacking `DistinctGapRun n H` into
pairwise distinctness on `i < j < H` eliminates `ℝ`, `Real.log`, `Real.rpow`, `DistinctGapRun`,
`Set.InjOn`, and `Filter.atTop` losslessly.
-/

namespace OMA.R_Erdos852_erdos_852_parts_i_R1

open Filter

/-- Bridge: `X = ⌊x⌋₊` discretization, `Real.log x ≤ 2 * Nat.log 2 X`, and `c = 1 / (k + 1)`
comparison reduce `Erdos852.erdos_852.parts.i` to pure-`ℕ` distinct prime-gap runs of length
`Nat.log 2 X < H ^ k`. -/
def H1 : Prop :=
  (∃ k X₀ : ℕ, 1 ≤ k ∧ ∀ X : ℕ, X₀ ≤ X →
    ∃ n H : ℕ, n < X ∧ Nat.log 2 X < H ^ k ∧
      ∀ i j : ℕ, i < j → j < H → primeGap (n + i) ≠ primeGap (n + j)) →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    ∃ n : ℕ, (n : ℝ) < x ∧ ∃ H : ℕ, (Real.log x) ^ c < (H : ℝ) ∧ Erdos852.DistinctGapRun n H

/-- Open core: there exist `k ≥ 1` and `X₀` such that for every `X ≥ X₀`, there exist `n < X` and
`H` with `Nat.log 2 X < H ^ k` such that `primeGap (n + i)` are pairwise distinct for `i < H`. -/
def H2 : Prop :=
  ∃ k X₀ : ℕ, 1 ≤ k ∧ ∀ X : ℕ, X₀ ≤ X →
    ∃ n H : ℕ, n < X ∧ Nat.log 2 X < H ^ k ∧
      ∀ i j : ℕ, i < j → j < H → primeGap (n + i) ≠ primeGap (n + j)

theorem main : H1 → H2 → type_of% @Erdos852.erdos_852.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos852_erdos_852_parts_i_R1
