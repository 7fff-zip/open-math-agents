import FormalConjectures.ErdosProblems.«324»

-- Reduction Erdos324.erdos_324.R1 of Erdős Problem 324
-- Credit: @Oceanswave

/-!
# Zero-Constant Coefficient-Tuple & Symmetry-Broken Reduction of Erdős Problem 324

Reduces Erdős Problem 324
(`∃ f : ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ)`)
into two exact, lossless components:
1. `H1`: **Polynomial Synthesis, Zero-Constant Normalization & Swap-Symmetry Bridge** — builds the
   explicit polynomial `f = ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i.1 + 1) : ℤ[X]`
   from a finite coefficient tuple `c : Fin d → ℤ` (normalizing the constant term to `0`), proves
   exact evaluation `f.eval x = ∑ i : Fin d, c i * x ^ (i.1 + 1)`, and lifts ordered pairwise
   injectivity (`a₁ ≤ a₂`) into full `Set.InjOn` over `{(a, b) | a < b}`.
2. `H2`: **Polynomial-Free Coefficient-Tuple Sum-Injectivity Core** — eliminates `Polynomial ℤ`,
   `Polynomial.eval`, `Set.InjOn`, constant terms, and symmetric duplicate pairs completely: there
   exist `d : ℕ` and `c : Fin d → ℤ` such that for all `a₁ < b₁`, `a₂ < b₂` with `a₁ ≤ a₂`,
   equality of `(∑ i, c i * (a₁ : ℤ)^(i.1+1)) + (∑ i, c i * (b₁ : ℤ)^(i.1+1))` and the `(a₂, b₂)`
   sum implies `a₁ = a₂ ∧ b₁ = b₂`.
-/

namespace OMA.R_Erdos324_erdos_324_R1

open scoped Polynomial

/-- Polynomial synthesis, zero-constant normalization, and swap-symmetry bridge: a finite
integer coefficient tuple with ordered pairwise sum-injectivity implies `Erdos324.erdos_324`. -/
def H1 : Prop :=
  (∃ (d : ℕ) (c : Fin d → ℤ),
    ∀ a₁ b₁ a₂ b₂ : ℕ, a₁ < b₁ → a₂ < b₂ → a₁ ≤ a₂ →
      (∑ i : Fin d, c i * (a₁ : ℤ) ^ (i.1 + 1)) + (∑ i : Fin d, c i * (b₁ : ℤ) ^ (i.1 + 1)) =
      (∑ i : Fin d, c i * (a₂ : ℤ) ^ (i.1 + 1)) + (∑ i : Fin d, c i * (b₂ : ℤ) ^ (i.1 + 1)) →
      a₁ = a₂ ∧ b₁ = b₂) →
  ∃ f : ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ)

/-- Polynomial-free coefficient-tuple sum-injectivity core: there exist `d : ℕ` and `c : Fin d → ℤ`
such that the polynomial evaluation `P(a) = ∑ i : Fin d, c i * (a : ℤ) ^ (i.1 + 1)` has all sums
`P(a) + P(b)` (`a < b`) distinct (checked under `a₁ ≤ a₂`). -/
def H2 : Prop :=
  ∃ (d : ℕ) (c : Fin d → ℤ),
    ∀ a₁ b₁ a₂ b₂ : ℕ, a₁ < b₁ → a₂ < b₂ → a₁ ≤ a₂ →
      (∑ i : Fin d, c i * (a₁ : ℤ) ^ (i.1 + 1)) + (∑ i : Fin d, c i * (b₁ : ℤ) ^ (i.1 + 1)) =
      (∑ i : Fin d, c i * (a₂ : ℤ) ^ (i.1 + 1)) + (∑ i : Fin d, c i * (b₂ : ℤ) ^ (i.1 + 1)) →
      a₁ = a₂ ∧ b₁ = b₂

theorem main : H1 → H2 → type_of% @Erdos324.erdos_324 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos324_erdos_324_R1
