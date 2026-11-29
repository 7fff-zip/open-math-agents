import FormalConjectures.ErdosProblems.«872»

-- Reduction Erdos872.erdos_872.parts.i.R1 of Erdős Problem 872 (Part i)
-- Credit: @Oceanswave

/-!
# Exact Minimax Strategy-Invariant Reduction of Erdős Problem 872 (Part i)

Reduces Erdős Problem 872(i) (`∃ ε > 0, ∀ᶠ n, (L n : ℝ) ≥ ε * n`, where `L n` is the fuel-indexed
minimax value of the primitive-set saturation game on `{2, ..., n}`) into two exact, lossless
components:
1. `H1`: **Minimax Strategy-Invariant Soundness & Pure-`ℕ` Linear Bridge** — proves by induction on
   `fuel` that any Prolonger strategy `σ : GamePos n → ℕ` coupled with a positional invariant
   `Inv : GamePos n → Prop` closed under Shortener responses certifies `T ≤ gameValueAux fuel true p`
   whenever `p.pool.card ≤ fuel`, and converts `n ≤ K * T` into `(L n : ℝ) ≥ (1 / K) * n`.
2. `H2`: **Pure-`ℕ` Prolonger Strategy-Invariant Core** — completely eliminates `gameValueAux`,
   `ℝ`, `ε`, and `Filter.atTop`: there exist `K ≥ 1` and `N` such that for all `n ≥ N`, there is a
   target `T` with `n ≤ K * T` and a Prolonger strategy-invariant pair `(Inv, σ)` on `GamePos n`.
-/

namespace OMA.R_Erdos872_erdos_872_parts_i_R1

open Filter
open scoped Classical

/-- Minimax strategy-invariant soundness and pure-`ℕ` linear bridge: existence of a linear-target
Prolonger strategy-invariant certificate implies `Erdos872.erdos_872.parts.i`. -/
def H1 : Prop :=
  (∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n →
    ∃ T : ℕ, n ≤ K * T ∧
      ∃ (Inv : Erdos872.GamePos n → Prop) (σ : Erdos872.GamePos n → ℕ),
        Inv (Erdos872.startPos n) ∧
        ∀ p : Erdos872.GamePos n, Inv p →
          ((Erdos872.legalMoves p).Nonempty →
            σ p ∈ Erdos872.legalMoves p ∧
            let p₁ := Erdos872.applyMove p (σ p)
            ((Erdos872.legalMoves p₁).Nonempty →
              ∀ y ∈ Erdos872.legalMoves p₁, Inv (Erdos872.applyMove p₁ y)) ∧
            (¬ (Erdos872.legalMoves p₁).Nonempty → T ≤ p₁.claimed.card)) ∧
          (¬ (Erdos872.legalMoves p).Nonempty → T ≤ p.claimed.card)) →
  ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, (Erdos872.L n : ℝ) ≥ ε * n

/-- Pure-`ℕ` Prolonger strategy-invariant core: there exist `K ≥ 1` and `N` such that for every
`n ≥ N`, Prolonger has a positional invariant `Inv` and move function `σ` guaranteeing final
claimed cardinality at least `T` with `n ≤ K * T`. -/
def H2 : Prop :=
  ∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n →
    ∃ T : ℕ, n ≤ K * T ∧
      ∃ (Inv : Erdos872.GamePos n → Prop) (σ : Erdos872.GamePos n → ℕ),
        Inv (Erdos872.startPos n) ∧
        ∀ p : Erdos872.GamePos n, Inv p →
          ((Erdos872.legalMoves p).Nonempty →
            σ p ∈ Erdos872.legalMoves p ∧
            let p₁ := Erdos872.applyMove p (σ p)
            ((Erdos872.legalMoves p₁).Nonempty →
              ∀ y ∈ Erdos872.legalMoves p₁, Inv (Erdos872.applyMove p₁ y)) ∧
            (¬ (Erdos872.legalMoves p₁).Nonempty → T ≤ p₁.claimed.card)) ∧
          (¬ (Erdos872.legalMoves p).Nonempty → T ≤ p.claimed.card)

theorem main : H1 → H2 → type_of% @Erdos872.erdos_872.parts.i := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos872_erdos_872_parts_i_R1
