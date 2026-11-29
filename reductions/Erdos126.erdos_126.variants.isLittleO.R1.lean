import FormalConjectures.ErdosProblems.«126»

-- Reduction Erdos126.erdos_126.variants.isLittleO.R1 of Erdős Problem 126 (o(n / log n) variant)
-- Credit: @Oceanswave

/-!
# Monotonicity & Dyadic-Scale `Finset` Reduction of Erdős Problem 126 (`o(n / log n)`)

Reduces Erdős Problem 126 (`f n = o(n / log n)` for the maximal lower bound `f` on the number of
distinct prime factors of `∏_{a ≠ b ∈ A} (a + b)` over `n`-element sets `A ⊆ ℕ`) into two exact,
lossless components:
1. `H1`: **Monotonicity & Dyadic-Scale Bridge** — proves `f` is monotone (`m ≤ n → f m ≤ f n`)
   via subset divisibility of `∏_{A.offDiag} (a + b)` (all summands are positive since `a ≠ b`),
   and deduces `f n = o(n / log n)` from explicit dyadic sets `A` of size `2 ^ k` with at most
   `ε * 2 ^ k / k` distinct prime factors.
2. `H2`: **Dyadic-Scale Smooth-Pairwise-Sum Construction Core** — for every `ε > 0`, eventually in
   `k` there exists `A : Finset ℕ` of size `2 ^ k` whose pairwise-sum product has at most
   `ε * 2 ^ k / k` distinct prime factors.
-/

namespace OMA.R_Erdos126_erdos_126_variants_isLittleO_R1

open Filter Asymptotics
open scoped Classical

/-- Monotonicity and dyadic-scale bridge: explicit `2 ^ k`-element sets `A` with
`ω(∏_{A.offDiag} (a + b)) ≤ ε * 2 ^ k / k` imply `f n = o(n / log n)` for any
`Erdos126.IsMaximalAddFactorsCard f`. -/
def H1 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ A : Finset ℕ, A.card = 2 ^ k ∧
      (((∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card : ℕ) : ℝ) ≤
        ε * (2 ^ k : ℝ) / (k : ℝ)) →
  ∀ (f : ℕ → ℕ), Erdos126.IsMaximalAddFactorsCard f →
    (fun n : ℕ => (f n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ))

/-- Dyadic-scale smooth-pairwise-sum construction core: for every `ε > 0`, for all sufficiently
large `k`, there exists a `2 ^ k`-element set `A ⊆ ℕ` whose pairwise-sum product
`∏_{a ≠ b ∈ A} (a + b)` has at most `ε * 2 ^ k / k` distinct prime factors. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ A : Finset ℕ, A.card = 2 ^ k ∧
      (((∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card : ℕ) : ℝ) ≤
        ε * (2 ^ k : ℝ) / (k : ℝ)

theorem main : H1 → H2 → type_of% @Erdos126.erdos_126.variants.isLittleO := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos126_erdos_126_variants_isLittleO_R1
