import Mathlib

/-!
# Are the nonnegative rationals diophantine with only two quantifiers?

Source: https://mathoverflow.net/questions/391906
Credit: Sudharsan Rajendiran

A subset `D ⊆ ℚ` is diophantine with `n` quantifiers if there is a polynomial
`f ∈ ℚ[X, Y₁, ..., Y_n]` with `D = {x ∈ ℚ | ∃ y₁, ..., y_n ∈ ℚ, f(x, y₁, ..., y_n) = 0}`.
The set `ℚ_{≥0}` satisfies this with `n = 3` (every nonnegative rational is a sum of three
squares or twice a sum of three squares) and not with `n = 1` (Hilbert irreducibility), so the
minimal `n` is `2` or `3`. The question (title): are the nonnegative rationals diophantine with
only two quantifiers? We state the affirmative answer: the minimal `n` is `2`.

Conventions: `f : MvPolynomial (Fin 3) ℚ`, variable `0` playing the role of `X` and variables
`1, 2` those of `Y₁, Y₂`; it is evaluated at `![x, y₁, y₂]`.
-/

namespace OMA.S_mo_391906

theorem main :
    ∃ f : MvPolynomial (Fin 3) ℚ, ∀ x : ℚ,
      0 ≤ x ↔ ∃ y₁ y₂ : ℚ, MvPolynomial.eval ![x, y₁, y₂] f = 0 := by
  sorry

end OMA.S_mo_391906
