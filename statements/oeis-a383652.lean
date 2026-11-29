import Mathlib

/-!
# OEIS A383652: primes whose neighbouring gaps have product less than (log p)^2

Source: https://oeis.org/A383652
Credit: Sudharsan Rajendiran

A383652 lists the primes `p` (necessarily `p ≥ 3`, so that a preceding prime exists) such that the
product of the gap preceding `p` and the gap following `p` is less than `(log p)^2`. The entry
conjectures that `lim_{n → ∞} n / PrimePi(a(n)) = 0.720268...`; we state that the limit exists and
equals a constant `c` with `0.720268 ≤ c < 0.720269` (the digits given).

Conventions: `Nat.nth Nat.Prime i` is the `(i+1)`-th prime; `p = Nat.nth Nat.Prime i` with `i ≥ 1`
has preceding gap `p - Nat.nth Nat.Prime (i - 1)` and following gap `Nat.nth Nat.Prime (i + 1) - p`;
`log` is the natural logarithm; `a n = Nat.nth InSeq (n - 1)` for `n ≥ 1` (offset 1).
-/

namespace OMA.S_oeis_a383652

/-- `p` is a prime (other than 2) whose preceding and following gaps have product less than
`(log p)^2`. -/
def InSeq (p : ℕ) : Prop :=
  ∃ i : ℕ, 1 ≤ i ∧ p = Nat.nth Nat.Prime i ∧
    ((((Nat.nth Nat.Prime i - Nat.nth Nat.Prime (i - 1)) *
        (Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i) : ℕ) : ℝ) < Real.log (p : ℝ) ^ 2)

/-- A383652(n), the `n`-th term (`n ≥ 1`). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth InSeq (n - 1)

theorem main :
    ∃ c : ℝ, 0.720268 ≤ c ∧ c < 0.720269 ∧
      Filter.Tendsto (fun n : ℕ => (n : ℝ) / (Nat.primeCounting (a n) : ℝ)) Filter.atTop
        (nhds c) := by
  sorry

end OMA.S_oeis_a383652
