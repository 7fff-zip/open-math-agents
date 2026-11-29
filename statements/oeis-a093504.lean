import Mathlib

/-!
# OEIS A093504: terms A093503(k) such that A093503(k) and A093503(k+1) are successive primes

Source: https://oeis.org/A093504
Credit: Sudharsan Rajendiran

A093503 is defined by `a(0) = 2` and `a(n) = ` the least prime `≥ a(n-1) + n`. A093504 lists
the values `A093503(k)` such that `A093503(k)` and `A093503(k+1)` are successive primes; its data
is `2, 3, 23, 113`. Klaus Brockhaus observed there are no further terms below A093503(1000000),
suggesting the conjecture that there are no other terms.

Conventions: `b` is A093503 with offset 0. Two primes `p < q` are successive when no prime lies
strictly between them. The conjecture is stated as: the set of all such values `b k` is exactly
`{2, 3, 23, 113}`.
-/

namespace OMA.S_oeis_a093504

/-- A093503: `b 0 = 2`, and `b (n + 1)` is the least prime `≥ b n + (n + 1)`. -/
noncomputable def b : ℕ → ℕ
  | 0 => 2
  | n + 1 => sInf {p : ℕ | p.Prime ∧ b n + (n + 1) ≤ p}

/-- `p` and `q` are successive primes: both prime, `p < q`, and no prime strictly between. -/
def Successive (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime

theorem main :
    {x : ℕ | ∃ k : ℕ, b k = x ∧ Successive (b k) (b (k + 1))} = {2, 3, 23, 113} := by
  sorry

end OMA.S_oeis_a093504
