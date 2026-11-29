import Mathlib

/-!
# OEIS A194428: a Collatz-like map n -> n/3 or 4n+a, every orbit reaches a cycle

Source: https://oeis.org/A194428
Credit: Sudharsan Rajendiran

A194428(n) is the number of iterations of the map `n -> n/3` if `n ≡ 0 (mod 3)`, `n -> 4n + a` if
`4n + a ≡ 0 (mod 3)` where `a = 1` or `2`, before reaching the end of the cycle (e.g.
`4 -> 18 -> 6 -> 2 -> 9 -> 3 -> 1 -> 6`, so `a(4) = 7`). The entry asks: starting with any positive
number, do we always reach the end of a cycle? It is conjectured that the answer is yes.

We state the conjecture as: for every positive integer `n` the orbit of `n` under the map is
eventually periodic, i.e. some iterate of `n` is repeated.

Conventions: for `n` not divisible by `3` the value `a ∈ {1, 2}` is uniquely determined:
`a = 2` if `n ≡ 1 (mod 3)` and `a = 1` if `n ≡ 2 (mod 3)`.
-/

namespace OMA.S_oeis_a194428

/-- The map: `n/3` if `3 ∣ n`, otherwise `4n + a` with `a ∈ {1, 2}` making it divisible by `3`. -/
def f (n : ℕ) : ℕ :=
  if n % 3 = 0 then n / 3 else if n % 3 = 1 then 4 * n + 2 else 4 * n + 1

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ i j : ℕ, i < j ∧ f^[i] n = f^[j] n := by
  sorry

end OMA.S_oeis_a194428
