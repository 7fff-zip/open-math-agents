import Mathlib

/-!
# OEIS A346063: a(n) = primepi(A039634(prime(n)^2 - 1))

Source: https://oeis.org/A346063
Credit: Sudharsan Rajendiran

A346063(n) = primepi(A039634(prime(n)^2 - 1)), where A039634 is the fixed point of
`n ↦ n/2 or (n-1)/2 until result is prime` (with `A039634(1) = 1` by convention). The entry
conjectures that iterating the map `k ↦ a(k)` eventually reaches `1` (e.g. `5 → 4 → 2 → 1`).

Conventions: A039634 is defined by `f(n) = 1` for `n ≤ 1`, `f(n) = n` for prime `n`, and otherwise
`f(n) = f(⌊n/2⌋)` (`⌊n/2⌋` is `n/2` or `(n-1)/2`); for `n ≥ 2` this ends at a prime since `2` and
`3` are prime. `prime(n) = Nat.nth Nat.Prime (n - 1)` and `primepi = Nat.primeCounting`. We state:
for every `k ≥ 1` some iterate `a^[i] k` equals `1`.
-/

namespace OMA.S_oeis_a346063

/-- A039634: repeatedly replace `n` by `⌊n/2⌋` until the result is prime (`1` for `n ≤ 1`). -/
def A039634 (n : ℕ) : ℕ :=
  if h : n ≤ 1 then 1 else if Nat.Prime n then n else A039634 (n / 2)
decreasing_by omega

/-- The `n`-th prime, 1-indexed. -/
noncomputable def prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- A346063(n) = primepi(A039634(prime(n)^2 - 1)). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.primeCounting (A039634 (prime n ^ 2 - 1))

theorem main : ∀ k : ℕ, 1 ≤ k → ∃ i : ℕ, a^[i] k = 1 := by
  sorry

end OMA.S_oeis_a346063
