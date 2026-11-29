import Mathlib

/-!
# Polynomially small multiples with base-p digits in {0, 1}

Source: https://mathoverflow.net/questions/203696
Credit: Sudharsan Rajendiran

The question asks: given a prime `p`, is there a constant `α = α(p)` such that every positive
integer `n` has a nonzero multiple `M = d n` with `M <= n^α` that is a sum of distinct powers of `p`
(equivalently, all base-`p` digits of `M` are `0` or `1`)? This is trivial for `p = 2`; an answer
gives the bound `exp(O(sqrt n))` but not a polynomial one. We state the affirmative answer.

Conventions: `α` is taken to be a natural number, which is equivalent to a real constant since
`n^α <= n^⌈α⌉` for `n >= 1`; the base-`p` digits are `Nat.digits p M`.
-/

namespace OMA.S_mo_203696

/-- `M` is a sum of distinct powers of `p`: all its base-`p` digits are at most `1`. -/
def ZeroOneDigits (p M : ℕ) : Prop :=
  ∀ d ∈ Nat.digits p M, d ≤ 1

theorem main :
    ∀ p : ℕ, p.Prime → ∃ α : ℕ, ∀ n : ℕ, 0 < n →
      ∃ M : ℕ, 0 < M ∧ n ∣ M ∧ M ≤ n ^ α ∧ ZeroOneDigits p M := by
  sorry

end OMA.S_mo_203696
