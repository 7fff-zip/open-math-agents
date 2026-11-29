import FormalConjectures.ErdosProblems.«670»

-- Reduction Erdos670.erdos_670.R1 of Erdős Problem 670
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Origin-anchored tuple and diameter-free reduction of Erdős Problem 670

For any finite set `A ⊆ ℝ^d` of `n ≥ 1` points with pairwise distances differing by at least `1`:
1. Enumerating `A` as an injective tuple `f : Fin n → EuclideanSpace ℝ (Fin d)` and translating by
   `-f 0` anchors `f 0 = 0` while preserving all pairwise distances.
2. Comparing ordered index pairs `(i, j)` with `i < j` eliminates `Sym2` and `HasSeparatedDistances`.
3. Discretizing `ε > 0` to `1 / k` (`k ≥ 1`) and exhibiting a pair `(i, j)` with
   `(k - 1) * n ^ 2 ≤ k * dist (f i) (f j)` eliminates `Metric.diam` and `Filter.atTop` losslessly.
-/

namespace OMA.R_Erdos670_erdos_670_R1

open Filter

/-- Bridge: translation-anchored enumeration and `Metric.dist_le_diam_of_mem` reduce
`Erdos670.erdos_670` to an origin-anchored tuple formulation without `Finset`, `Sym2`, or `diam`. -/
def H1 : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (hn1 : 1 ≤ n),
    ∀ f : Fin n → EuclideanSpace ℝ (Fin d),
      f ⟨0, by omega⟩ = 0 →
      (∀ i j u v : Fin n, i < j → u < v → (i, j) ≠ (u, v) →
        1 ≤ |dist (f i) (f j) - dist (f u) (f v)|) →
      ∃ i j : Fin n, ((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 ≤ (k : ℝ) * dist (f i) (f j)) →
  ∀ d : ℕ, 1 ≤ d → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset (EuclideanSpace ℝ (Fin d)), A.card = n → Erdos670.HasSeparatedDistances A →
      (1 - ε) * (n : ℝ) ^ 2 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin d)))

/-- Open core: for every dimension `d ≥ 1` and `k ≥ 1`, for all large `n`, every origin-anchored
configuration `f : Fin n → EuclideanSpace ℝ (Fin d)` (`f 0 = 0`) whose unordered pairwise distances
differ by at least `1` contains a pair `(i, j)` with `(k - 1) * n ^ 2 ≤ k * dist (f i) (f j)`. -/
def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (hn1 : 1 ≤ n),
    ∀ f : Fin n → EuclideanSpace ℝ (Fin d),
      f ⟨0, by omega⟩ = 0 →
      (∀ i j u v : Fin n, i < j → u < v → (i, j) ≠ (u, v) →
        1 ≤ |dist (f i) (f j) - dist (f u) (f v)|) →
      ∃ i j : Fin n, ((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 ≤ (k : ℝ) * dist (f i) (f j)

theorem main : H1 → H2 → type_of% @Erdos670.erdos_670 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos670_erdos_670_R1
