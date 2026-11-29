import FormalConjectures.ErdosProblems.«197»

-- Reduction Erdos197.erdos_197.R1 of Erdős Problem 197
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Complementary Injective-Sequence Reduction of Erdős Problem 197

Reduces Erdős Problem 197
(`∃ A B : Set ℕ, IsCompl A B ∧ (∃ f : ℕ ≃ A, ¬HasMonotoneAP (Subtype.val ∘ f) 3) ∧ (∃ g : ℕ ≃ B, ¬HasMonotoneAP (Subtype.val ∘ g) 3)`)
into two exact, lossless components:
1. `H1`: **Range-Complement `Equiv` Construction & `HasMonotoneAP` 3-Term Elimination Bridge** —
   constructs complementary sets `A = Set.range u`, `B = Set.range v` satisfying `IsCompl A B`
   and bijections `ℕ ≃ A`, `ℕ ≃ B` from complementary injective sequences `u, v : ℕ → ℕ`, and proves
   that `∀ i < j < k, u i + u k ≠ 2 * u j` eliminates both increasing and decreasing 3-term
   arithmetic progressions (`¬ HasMonotoneAP u 3`).
2. `H2`: **Pure-`ℕ` Complementary 3-AP-Free Sequence Core** — eliminates `Set ℕ`, `IsCompl`, `Equiv`,
   `HasMonotoneAP`, and `List` completely: there exist injective sequences `u, v : ℕ → ℕ` whose
   ranges partition `ℕ` (`∀ x, (∃ i, u i = x) ↔ ¬ ∃ j, v j = x`) such that neither `u` nor `v`
   satisfies `seq i + seq k = 2 * seq j` for any `i < j < k`.
-/

namespace OMA.R_Erdos197_erdos_197_R1

open Set

/-- Range-complement `Equiv` construction and `HasMonotoneAP` 3-term elimination bridge: two
complementary injective sequences avoiding `i < j < k, seq i + seq k = 2 * seq j` imply
`Erdos197.erdos_197`. -/
def H1 : Prop :=
  (∃ u v : ℕ → ℕ,
    Function.Injective u ∧ Function.Injective v ∧
    (∀ x : ℕ, (∃ i : ℕ, u i = x) ↔ ¬ ∃ j : ℕ, v j = x) ∧
    (∀ i j k : ℕ, i < j → j < k → u i + u k ≠ 2 * u j) ∧
    (∀ i j k : ℕ, i < j → j < k → v i + v k ≠ 2 * v j)) →
  ∃ A B : Set ℕ, IsCompl A B ∧
    (∃ f : ℕ ≃ A, ¬HasMonotoneAP (Subtype.val ∘ f) 3) ∧
    (∃ g : ℕ ≃ B, ¬HasMonotoneAP (Subtype.val ∘ g) 3)

/-- Pure-`ℕ` complementary 3-AP-free sequence core: there exist injective sequences `u, v : ℕ → ℕ`
whose ranges partition `ℕ` such that neither contains indices `i < j < k` with
`seq i + seq k = 2 * seq j`. -/
def H2 : Prop :=
  ∃ u v : ℕ → ℕ,
    Function.Injective u ∧ Function.Injective v ∧
    (∀ x : ℕ, (∃ i : ℕ, u i = x) ↔ ¬ ∃ j : ℕ, v j = x) ∧
    (∀ i j k : ℕ, i < j → j < k → u i + u k ≠ 2 * u j) ∧
    (∀ i j k : ℕ, i < j → j < k → v i + v k ≠ 2 * v j)

theorem main : H1 → H2 → type_of% @Erdos197.erdos_197 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos197_erdos_197_R1
