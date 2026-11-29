import Mathlib

/-!
# OEIS A229570: primes of the form p*q + 30 with p, q consecutive primes

Source: https://oeis.org/A229570
Credit: Sudharsan Rajendiran

A229570 lists the primes of the form `p*q + 30`, where `p` and `q` are consecutive primes. The OEIS
entry conjectures that, for `p` up to `48611` (the 5000th prime), the expression `p*q + c` with `p, q`
consecutive primes and `c = 30` generates more primes than any other value of `c` in the range
`1 < c < 100`.

Conventions: `count c` is the number of indices `i < 5000` such that
`Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) + c` is prime, i.e. `p` runs over the first 5000
primes `2, ..., 48611` and `q` is the next prime. More primes is stated as a strict inequality.
-/

namespace OMA.S_oeis_a229570

/-- Number of `p` among the first 5000 primes (with `q` the next prime) such that `p*q + c` is prime. -/
noncomputable def count (c : ℕ) : ℕ :=
  ((Finset.range 5000).filter fun i =>
    (Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) + c).Prime).card

/-- Conjecture: `c = 30` gives strictly more primes than every other `c` with `1 < c < 100`. -/
theorem main : ∀ c : ℕ, 1 < c → c < 100 → c ≠ 30 → count c < count 30 := by
  sorry

end OMA.S_oeis_a229570
