import Mathlib

/-!
# OEIS A085057: smallest integer `a b c ⋯ / p q r ⋯` using `1, …, 2n` once each

Source: https://oeis.org/A085057
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the smallest integer of the form `a·b·c⋯ / p·q·r⋯`, where the numerator and the
denominator contain `n` numbers each and `a, b, c, …, p, q, r, …` are all the integers from `1` to
`2n` (offset 1: `2, 6, 5, 70, 7, 231, 858, …`; e.g. `a(3) = (2·5·6)/(1·3·4) = 5`). The entry notes
that `a(n)` is bounded below by the squarefree part of `(2n)!` (and above by `C(2n, n)`), and
states the conjecture (D. Reble, 2003): `a(n)` always equals that lower bound.

Conventions:
* A choice of numerator is a set `A ⊆ {1, …, 2n}` with `n` elements, the denominator being the
  complement `B`; the quotient is an integer `m` exactly when `m · ∏ B = ∏ A`.
* The squarefree part of `x ≥ 1` (A007913) is the product of the primes dividing `x` to an odd
  power, `∏_{p ∣ x} p^(v_p(x) mod 2)`.
* The conjecture: for every `n ≥ 1`, the least such integer `m` is the squarefree part of `(2n)!`.
-/

namespace OMA.S_oeis_a085057

/-- The squarefree part of `x`: the product of the primes dividing `x` to an odd power. -/
def sqfreePart (x : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors, p ^ (x.factorization p % 2)

/-- `m` is an integer value `∏ A / ∏ B` for a split of `{1, …, 2n}` into two halves `A`, `B`. -/
def IsValue (n m : ℕ) : Prop :=
  ∃ A ⊆ Finset.Icc 1 (2 * n), A.card = n ∧ m * ∏ i ∈ Finset.Icc 1 (2 * n) \ A, i = ∏ i ∈ A, i

/-- The conjecture stated in the entry: `a(n)` equals the squarefree part of `(2n)!`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | IsValue n m} (sqfreePart (2 * n).factorial) := by
  sorry

end OMA.S_oeis_a085057
