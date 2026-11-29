import FormalConjectures.ErdosProblems.«143»

-- Reduction Erdos143.erdos_143.parts.ii.R1 of Erdős Problem 143 — ii
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Order-enumerated partial-sum reduction of Erdős Problem 143 (ii)

For any well-separated set `A ⊆ (1, ∞)` (`∀ x ≠ y ∈ A, ∀ k ≥ 1, |k x - y| ≥ 1`), taking `k = 1`
shows `A` is 1-separated, so `x ↦ ⌊x⌋₊` is strictly increasing and injective on `A`. Hence:
1. `A ∩ (1, 2]` is finite (in fact at most one point), contributing finitely many terms.
2. `A ∩ (2, ∞)` is infinite and admits a strictly increasing enumeration `a : ℕ → ℝ` with
   `a i > 2`, `a i + 1 ≤ a (i + 1)`, and `∀ i ≠ j, ∀ k ≥ 1, 1 ≤ |k · a i - a j|`.

Since `1 / (a i * Real.log (a i)) ≥ 0`, summability over the subtype `A` reduces losslessly to
uniformly bounded finite partial sums `∑_{i < N} 1 / (a i * Real.log (a i)) ≤ C`.
-/

namespace OMA.R_Erdos143_erdos_143_parts_ii_R1

/-- Bridge: 1-separation floor-enumeration of `A ∩ (2, ∞)` and finite-part splitting reduce
summability of `1 / (x * log x)` over any `WellSeparatedSet A` to bounded partial sums over
strictly 1-separated sequences in `(2, ∞)`. -/
def H1 : Prop :=
  (∀ a : ℕ → ℝ, (∀ i, 2 < a i) → (∀ i, a i + 1 ≤ a (i + 1)) →
    (∀ i j, i ≠ j → ∀ k : ℕ, 1 ≤ k → 1 ≤ |(k : ℝ) * a i - a j|) →
    ∃ C : ℝ, ∀ N : ℕ, ∑ i ∈ Finset.range N, 1 / (a i * Real.log (a i)) ≤ C) →
  ∀ (A : Set ℝ), Erdos143.WellSeparatedSet A →
    Summable fun (x : A) ↦ 1 / ((x : ℝ) * Real.log x)

/-- Open core: for every sequence `a : ℕ → ℝ` in `(2, ∞)` with `a i + 1 ≤ a (i + 1)` and
`|k · a i - a j| ≥ 1` for all `i ≠ j` and `k ≥ 1`, the partial sums
`∑_{i < N} 1 / (a i * Real.log (a i))` are uniformly bounded. -/
def H2 : Prop :=
  ∀ a : ℕ → ℝ, (∀ i, 2 < a i) → (∀ i, a i + 1 ≤ a (i + 1)) →
    (∀ i j, i ≠ j → ∀ k : ℕ, 1 ≤ k → 1 ≤ |(k : ℝ) * a i - a j|) →
    ∃ C : ℝ, ∀ N : ℕ, ∑ i ∈ Finset.range N, 1 / (a i * Real.log (a i)) ≤ C

theorem main : H1 → H2 → type_of% @Erdos143.erdos_143.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos143_erdos_143_parts_ii_R1
