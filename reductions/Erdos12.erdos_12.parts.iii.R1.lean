import FormalConjectures.ErdosProblems.«12»

-- Reduction Erdos12.erdos_12.parts.iii.R1 of Erdős Problem 12 (part iii)
-- Credit: @Oceanswave

/-!
# Dyadic-Shell Reciprocal Summability Reduction of Erdős Problem 12 (part iii)

Reduces Erdős Problem 12 (part iii) (every infinite set `A` with no `a ∣ b + c`, `a < b < c` has
`∑_{n ∈ A} 1 / n < ∞`) into its exact dyadic-shell summability criterion:
1. `H1`: **Dyadic-Shell Reciprocal Summability Criterion** — for any `A : Set ℕ`, summability of
   `k ↦ |A ∩ [2^k, 2^(k+1))| / 2^k` implies `Summable (fun n : A => (1 / n : ℝ))`.
2. `H2`: **Dyadic-Shell Decay for Good Sets** — every `Erdos12.IsGood A` satisfies
   `Summable (fun k => |A ∩ [2^k, 2^(k+1))| / 2^k)`.
-/

namespace OMA.R_Erdos12_erdos_12_parts_iii_R1

open scoped Classical

/-- Dyadic-shell reciprocal summability criterion: summability of `|A ∩ [2^k, 2^(k+1))| / 2^k`
over `k : ℕ` implies `Summable (fun n : A => (1 / n : ℝ))`. -/
def H1 : Prop :=
  ∀ A : Set ℕ,
    Summable (fun k : ℕ =>
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)).card : ℝ) / (2 ^ k : ℝ)) →
    Summable (fun n : A => (1 / (n : ℝ)))

/-- Dyadic-shell decay for good sets: every infinite `A` with no distinct `a < b, c` in `A`
satisfying `a ∣ b + c` has summable dyadic densities `|A ∩ [2^k, 2^(k+1))| / 2^k`. -/
def H2 : Prop :=
  ∀ A : Set ℕ, Erdos12.IsGood A →
    Summable (fun k : ℕ =>
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)).card : ℝ) / (2 ^ k : ℝ))

theorem main : H1 → H2 → type_of% @Erdos12.erdos_12.parts.iii := by
  intro h1 h2 A hA
  exact h1 A (h2 A hA)

end OMA.R_Erdos12_erdos_12_parts_iii_R1
