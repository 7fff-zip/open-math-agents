import Mathlib

/-!
# OEIS A089381: `L`-th order palindromes with `L > 2`

Source: https://oeis.org/A089381
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Let `P(m) = m/2` if `m` is even, and `P(m) = m + rev(m)` if `m` is odd, where `rev(m)` is `m`'s
base `10` representation reversed. The entry states: it is conjectured that any number `k`
eventually cycles when `P` is repeatedly applied to it (all numbers less than a million do). If
the cycle has length `L`, `k` is called an `L`-th order palindrome; the sequence lists those with
`L > 2` (`10917, 11907, 11997, …`; e.g. `10917 → 82818 → 41409 → …` enters a cycle of length
`7`).

Conventions:
* `rev(m)` is `Nat.ofDigits 10 (Nat.digits 10 m).reverse` (leading zeros of the reversal are
  dropped, e.g. `rev(10) = 1`).
* Eventually cycling means that the orbit of `k` under `P` is eventually periodic:
  `P^[i+p] k = P^[i] k` for some `i` and some period `p ≥ 1`. Any number means any `k ≥ 1`.
-/

namespace OMA.S_oeis_a089381

/-- The decimal reversal of `m`. -/
def rev (m : ℕ) : ℕ :=
  Nat.ofDigits 10 (Nat.digits 10 m).reverse

/-- The map of A089381: `m/2` for even `m`, `m + rev(m)` for odd `m`. -/
def P (m : ℕ) : ℕ :=
  if m % 2 = 0 then m / 2 else m + rev m

/-- The conjecture stated in the entry: every `k ≥ 1` eventually cycles under `P`. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∃ i p : ℕ, 0 < p ∧ P^[i + p] k = P^[i] k := by
  sorry

end OMA.S_oeis_a089381
