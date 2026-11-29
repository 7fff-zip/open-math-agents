import Mathlib

/-!
# MathOverflow 139457: Diophantine approximation by norms from `ℚ(√-1)`

Source: https://mathoverflow.net/questions/139457
Credit: Sudharsan Rajendiran

For irrational `α`, continued fractions give infinitely many rationals `p/q` with
`|qα - p| ≤ C/q` for an absolute constant `C > 0`. The question asks whether this remains true when
`p/q` is also required to be the norm of an element of `ℚ(√-1)`, i.e. a sum `a^2 + b^2` of two
rational squares. We state the affirmative answer.

Reading: norms from `ℚ(√-1)` are nonnegative, so for `α < 0` no such approximations exist; we take
the evident reading `α > 0`. A rational `p/q` is written in lowest terms (`p = r.num`, `q = r.den`).
-/

namespace OMA.S_mo_139457

/-- `r` is a norm from `ℚ(√-1)`: `r = a^2 + b^2` with `a, b ∈ ℚ`. -/
def IsGaussNorm (r : ℚ) : Prop := ∃ a b : ℚ, r = a ^ 2 + b ^ 2

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, Irrational α → 0 < α →
      {r : ℚ | IsGaussNorm r ∧ |(r.den : ℝ) * α - r.num| ≤ C / r.den}.Infinite := by
  sorry

end OMA.S_mo_139457
