import Mathlib

/-!
# OEIS A104638: Number of odd digits in n-th prime

Source: https://oeis.org/A104638
Credit: Sudharsan Rajendiran

A104638(n) is the number of odd decimal digits of the `n`-th prime (offset 1). Robert Israel
(Jan 12 2016) notes that `a(n) = 2` whenever `prime(n)` lies in A159352, the primes of the form
`1 0...0 3` (a `1`, then zero or more `0`s, then a `3`; i.e. `10^k + 3` with `k ≥ 1`), and that
A159352 is conjectured to be infinite. We state that conjecture: there are infinitely many primes of
the form `10^k + 3`, `k ≥ 1` (which would give infinitely many `n` with `a(n) = 2`).

Conventions: the decimal string `1 [0]_m 3` with `m ≥ 0` zeros is the number `10^(m+1) + 3`.
-/

namespace OMA.S_oeis_a104638

/-- A104638(n): the number of odd decimal digits of the `n`-th prime (`n ≥ 1`). -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Nat.digits 10 (Nat.nth Nat.Prime (n - 1))).filter (fun d => d % 2 = 1)).length

/-- A159352: the primes of the form `1 [0]_m 3`, i.e. `10^k + 3` with `k ≥ 1`. -/
def A159352 : Set ℕ := {p | p.Prime ∧ ∃ k : ℕ, 1 ≤ k ∧ p = 10 ^ k + 3}

theorem main : A159352.Infinite := by
  sorry

end OMA.S_oeis_a104638
