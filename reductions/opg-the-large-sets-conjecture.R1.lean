import OMAStatements.S_opg_the_large_sets_conjecture

/-!
# The large sets conjecture: split off sets containing all multiples of some `d₀`

H1 is the case where `L` contains every positive multiple of some `d₀ > 0`. Then `L` is
`r`-large for every `r`: colour `x ↦ f (1 + d₀ x)` and apply van der Waerden's theorem
(as a monochromatic homothetic copy of `{0, …, m}`) to get a monochromatic progression
`1 + d₀ b + i · d₀ a` whose common difference `d₀ a` lies in `L`.
H2 is the remaining case: for every `d₀ > 0` some positive multiple of `d₀` is missing from `L`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_the_large_sets_conjecture_R1

open OMA.S_opg_the_large_sets_conjecture

/-- `L` contains all positive multiples of some `d₀ > 0`. -/
def H1 : Prop :=
  ∀ L : Set ℕ, (∀ d ∈ L, 0 < d) → (∃ d₀ > 0, ∀ k > 0, k * d₀ ∈ L) → IsLarge L 2 →
    ∀ r : ℕ, 0 < r → IsLarge L r

/-- The remaining case: no set of all positive multiples of some `d₀ > 0` lies inside `L`. -/
def H2 : Prop :=
  ∀ L : Set ℕ, (∀ d ∈ L, 0 < d) → (¬ ∃ d₀ > 0, ∀ k > 0, k * d₀ ∈ L) → IsLarge L 2 →
    ∀ r : ℕ, 0 < r → IsLarge L r

theorem main : H1 → H2 → type_of% @OMA.S_opg_the_large_sets_conjecture.main := by
  intro h1 h2 L hL h2L
  by_cases h : ∃ d₀ > 0, ∀ k > 0, k * d₀ ∈ L
  · exact h1 L hL h h2L
  · exact h2 L hL h h2L

end OMA.R_opg_the_large_sets_conjecture_R1
