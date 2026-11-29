import Mathlib

/-!
# OEIS A288244: k with prime(k) prime(k+1) prime(k+2) mod prime(k+3) even

Source: https://oeis.org/A288244
Credit: Sudharsan Rajendiran

A288244 lists the numbers `k` such that `prime(k) * prime(k+1) * prime(k+2) mod prime(k+3)` is even.
The OEIS entry records `a(971) = 325850` and asks whether there are more terms; Charles R Greathouse IV
(Jun 2017) remarks that this conjecture (no further terms) is almost surely true. We state it as:
every term is at most `325850`, i.e. for every `k > 325850` the residue is odd.

Conventions: `prime k` is the `k`-th prime with `prime 1 = 2`, i.e. `Nat.nth Nat.Prime (k - 1)`.
-/

namespace OMA.S_oeis_a288244

/-- The `k`-th prime, 1-indexed (`prime 1 = 2`). -/
noncomputable def prime (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime (k - 1)

/-- `k` is a term of A288244. -/
def IsTerm (k : ℕ) : Prop :=
  1 ≤ k ∧ Even (prime k * prime (k + 1) * prime (k + 2) % prime (k + 3))

/-- Conjecture: A288244 has no terms beyond `a(971) = 325850`. -/
theorem main : ∀ k : ℕ, IsTerm k → k ≤ 325850 := by
  sorry

end OMA.S_oeis_a288244
