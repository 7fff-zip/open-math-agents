import Mathlib

/-!
# OEIS A319385: Collatz trajectories with integral sum of m/phi(m)

Source: https://oeis.org/A319385
Credit: Sudharsan Rajendiran

A319385 lists the numbers `m` such that `Σ x/phi(x)`, summed over the Collatz trajectory
`m, f(m), f(f(m)), ..., 1`, is an integer. The entry lists the corresponding integer values
`1, 3, 5, 7, 9, 21, 11, ...` and states that conjecturally all odd numbers are present. We state this
part (the remark that even values are rare is not precise and is omitted): every odd `k` is the value
of the sum for some `m` whose Collatz trajectory reaches 1.

Conventions: `f m = m / 2` for even `m`, `3m + 1` for odd `m`. The trajectory of `m` up to its first
visit of 1 at step `t` is `f^[i] m` for `i ≤ t`; the sum is taken in `ℚ` with `Nat.totient`.
-/

namespace OMA.S_oeis_a319385

/-- The Collatz map. -/
def f (m : ℕ) : ℕ := if Even m then m / 2 else 3 * m + 1

/-- The sum of `x / phi(x)` over the first `t + 1` terms `m, f m, ..., f^[t] m` of the trajectory. -/
noncomputable def trajSum (m t : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (t + 1), ((f^[i] m : ℕ) : ℚ) / (Nat.totient (f^[i] m) : ℚ)

theorem main : ∀ k : ℕ, Odd k → ∃ m t : ℕ, 1 ≤ m ∧ f^[t] m = 1 ∧ (∀ i < t, f^[i] m ≠ 1) ∧
    trajSum m t = k := by
  sorry

end OMA.S_oeis_a319385
