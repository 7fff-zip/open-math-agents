import Mathlib

/-!
# OEIS A054763: Residues of consecutive prime differences modulo 6

Source: https://oeis.org/A054763
Credit: Sudharsan Rajendiran

A054763(n) = (prime(n+1) - prime(n)) mod 6 for n >= 1, where prime(1) = 2. Alex Ratushnyak
conjectured (Apr 18 2012) that the percentage of zeros in A054763 asymptotically tends to 50%.
We state this as: the proportion of indices `1 ≤ k ≤ N` with `a k = 0` tends to `1/2` as `N → ∞`.

Conventions: `Nat.nth Nat.Prime 0 = 2`, so the OEIS prime(n) is `Nat.nth Nat.Prime (n - 1)` and
`a n = (Nat.nth Nat.Prime n - Nat.nth Nat.Prime (n - 1)) % 6` for `n ≥ 1` (offset 1).
-/

namespace OMA.S_oeis_a054763

/-- A054763(n) for `n ≥ 1`: the difference of the `(n+1)`-st and `n`-th primes, modulo 6. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Nat.nth Nat.Prime n - Nat.nth Nat.Prime (n - 1)) % 6

/-- Conjecture (Ratushnyak): the natural density of zeros among `a 1, a 2, ...` is `1/2`. -/
theorem main :
    Filter.Tendsto
      (fun N : ℕ => ((((Finset.Icc 1 N).filter (fun k => a k = 0)).card : ℕ) : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
  sorry

end OMA.S_oeis_a054763
