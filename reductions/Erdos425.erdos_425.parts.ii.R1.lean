import FormalConjectures.ErdosProblems.«425»

-- Reduction Erdos425.erdos_425.parts.ii.R1 of Erdős Problem 425 (Part ii)
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` `(2r)`-th Power-Lifting Reduction of Erdős Problem 425 (Part ii)

Reduces Erdős Problem 425(ii) (`∀ r ≥ 1, ∃ C > 0, ∀ᶠ n, ∀ A ⊆ Icc 1 n, RProductsDistinct r A → |A| ≤ π(n) + C n^((r+1)/(2r))`)
into two exact, lossless components:
1. `H1`: **Pure-`ℕ` `(2r)`-th Power-Lifting & Excess-Cardinality Bridge** — handles the case
   `A.card ≤ Nat.primeCounting n` trivially and raises the pure-`ℕ` excess bound
   `(A.card - Nat.primeCounting n) ^ (2 * r) ≤ K * n ^ (r + 1)` to the `1 / (2 * r)`-th power in
   `ℝ`, yielding `(A.card : ℝ) ≤ π(n) + (max K 1)^(1/(2r)) * n^((r+1)/(2r))`.
2. `H2`: **Pure-`ℕ` `r`-Product Excess Core** — eliminates `ℝ`, `C`, `rpow`, and `Filter.atTop`:
   for every `r ≥ 1`, there exist `K, N` such that for all `n ≥ N` and every `A ⊆ Icc 1 n` with
   distinct `r`-fold products, `(A.card - Nat.primeCounting n) ^ (2 * r) ≤ K * n ^ (r + 1)`.
-/

namespace OMA.R_Erdos425_erdos_425_parts_ii_R1

open Filter
open scoped Topology Classical

/-- Pure-`ℕ` `(2r)`-th power-lifting and excess-cardinality bridge: pure-`ℕ` bounds
`(A.card - Nat.primeCounting n) ^ (2 * r) ≤ K * n ^ (r + 1)` imply `Erdos425.erdos_425.parts.ii`. -/
def H1 : Prop :=
  (∀ r : ℕ, 1 ≤ r → ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → Erdos425.RProductsDistinct r A →
      (A.card - Nat.primeCounting n) ^ (2 * r) ≤ K * n ^ (r + 1)) →
  ∀ r : ℕ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → Erdos425.RProductsDistinct r A →
      (A.card : ℝ) ≤ (Nat.primeCounting n : ℝ) +
        C * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))

/-- Pure-`ℕ` `r`-product excess core: for every `r ≥ 1`, there exist `K, N : ℕ` such that for all
`n ≥ N` and every `A ⊆ Finset.Icc 1 n` satisfying `RProductsDistinct r A`,
`(A.card - Nat.primeCounting n) ^ (2 * r) ≤ K * n ^ (r + 1)`. -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → Erdos425.RProductsDistinct r A →
      (A.card - Nat.primeCounting n) ^ (2 * r) ≤ K * n ^ (r + 1)

theorem main : H1 → H2 → type_of% @Erdos425.erdos_425.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos425_erdos_425_parts_ii_R1
