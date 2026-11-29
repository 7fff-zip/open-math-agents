import FormalConjectures.ErdosProblems.«1088»

-- Reduction Erdos1088.erdos_1088.R1 of Erdős Problem 1088
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# `sInf`-free and `logb`-free power-bound reduction of Erdős Problem 1088

Unpacking `f d n = sInf (cardSet d n)` via `Nat.sInf_le`, replacing `Real.logb 2 (f d n) =o[atTop] d`
with the pure-`ℕ` power bound `m ^ k ≤ 2 ^ d` for every `k ≥ 1`, and proving that pairwise distinct
unordered distances on an `n`-point subset `A` imply `distinctDistances A = n.choose 2` (via
`Sym2.card_image_offDiag`) eliminates `Erdos1088.f`, `sInf`, `cardSet`, `PairwiseDistancesDistinct`,
`distinctDistances`, `Real.logb`, `=o[atTop]`, and `Filter.atTop` completely.
-/

namespace OMA.R_Erdos1088_erdos_1088_R1

open Filter
open scoped EuclideanGeometry

/-- Bridge: `Nat.sInf_le`, `Sym2.card_image_offDiag` injectivity, and `m ^ k ≤ 2 ^ d` base-2
logarithm bounds reduce `Erdos1088.erdos_1088` to explicit `m`-point Euclidean forcing without
`f`, `sInf`, `distinctDistances`, `Real.logb`, or `=o[atTop]`. -/
def H1 : Prop :=
  (∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    ∃ m : ℕ, n ≤ m ∧ m ^ k ≤ 2 ^ d ∧
      ∀ S : Finset (ℝ^d), S.card = m →
        ∃ A : Finset (ℝ^d), A ⊆ S ∧ A.card = n ∧
          ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A,
            a ≠ b → c ≠ e → dist a b = dist c e → s(a, b) = s(c, e)) →
  ∀ n ≥ 3, (fun d : ℕ ↦ Real.logb 2 (Erdos1088.f d n : ℝ)) =o[atTop] (fun d : ℕ ↦ (d : ℝ))

/-- Open core: for every `n ≥ 3` and `k ≥ 1`, for all sufficiently large dimensions `d`, there is
`m ≥ n` with `m ^ k ≤ 2 ^ d` such that every `m`-point subset `S ⊆ ℝ^d` contains an `n`-point
subset `A` whose unordered pairwise distances are all distinct. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    ∃ m : ℕ, n ≤ m ∧ m ^ k ≤ 2 ^ d ∧
      ∀ S : Finset (ℝ^d), S.card = m →
        ∃ A : Finset (ℝ^d), A ⊆ S ∧ A.card = n ∧
          ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A,
            a ≠ b → c ≠ e → dist a b = dist c e → s(a, b) = s(c, e)

theorem main : H1 → H2 → type_of% @Erdos1088.erdos_1088 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1088_erdos_1088_R1
