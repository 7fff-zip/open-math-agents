import FormalConjectures.ErdosProblems.«749»

-- Reduction Erdos749.erdos_749.R1 of Erdős Problem 749
-- Credit: @Oceanswave

/-!
# Uniform Finite-Window & Bounded-Representation Reduction of Erdős Problem 749

Reduces Erdős Problem 749 (existence of `A ⊆ ℕ` with `lowerDensity (A + A) ≥ 1 - ε` and
`sumRep A ≪ 1`) into two exact, lossless components:
1. `H1`: **Rational-Grid & Uniform Finite-Window Bridge** — translating discrete precision `1 / k`,
   uniform global representation caps `∀ n, sumRep A n ≤ C`, and eventual prefix counts
   `|(A + A) ∩ [0, N)| ≥ (1 - 1 / k) * N` into `lowerDensity (A + A) ≥ 1 - ε` and `sumRep A ≪ 1`.
2. `H2`: **Discrete Uniform Additive-Basis Core** — for every `k ≥ 1`, existence of `A`, `C`, `N0`
   with `∀ n, sumRep A n ≤ C` and `∀ N ≥ N0, (1 - 1 / k) * N ≤ |(A + A) ∩ [0, N)|`.
-/

namespace OMA.R_Erdos749_erdos_749_R1

open Filter Set Pointwise AdditiveCombinatorics Asymptotics
open scoped Classical

/-- Rational-grid and uniform finite-window bridge: uniform representation caps and eventual
prefix-count lower bounds at precision `1 / k` imply `Erdos749.erdos_749`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k →
    ∃ (A : Set ℕ) (C N0 : ℕ),
      (∀ n : ℕ, sumRep A n ≤ C) ∧
      (∀ N : ℕ, N0 ≤ N →
        (1 - 1 / (k : ℝ)) * (N : ℝ) ≤
          (((Finset.range N).filter (fun n => n ∈ A + A)).card : ℝ))) →
  ∀ ε > (0 : ℝ), ∃ A : Set ℕ, 1 - ε ≤ lowerDensity (A + A) ∧
    ((Nat.cast (R := ℝ) ∘ sumRep A) =O[atTop] (fun _ : ℕ => (1 : ℝ)))

/-- Discrete uniform additive-basis core: for every `k ≥ 1`, there exist `A ⊆ ℕ`, `C : ℕ`, and
`N0 : ℕ` such that every integer has at most `C` representations in `A + A` and every prefix
`[0, N)` for `N ≥ N0` contains at least `(1 - 1 / k) * N` elements of `A + A`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ (A : Set ℕ) (C N0 : ℕ),
      (∀ n : ℕ, sumRep A n ≤ C) ∧
      (∀ N : ℕ, N0 ≤ N →
        (1 - 1 / (k : ℝ)) * (N : ℝ) ≤
          (((Finset.range N).filter (fun n => n ∈ A + A)).card : ℝ))

theorem main : H1 → H2 → type_of% @Erdos749.erdos_749 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos749_erdos_749_R1
