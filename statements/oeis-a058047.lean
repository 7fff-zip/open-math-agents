import Mathlib

/-!
# A058047: primes whose generalized Collatz sequences cycle through 1

Source: https://oeis.org/A058047
Credit: @gaudinfrederic

Definition (OEIS, Frank Ellermann): for each prime `P` consider the
generalized Collatz sequence of each integer `N > 1` defined by
`c(0) = N`, `c(m+1) = c(m) * P + 1` if `F > P`, otherwise
`c(m+1) = c(m) / F`, where `F` is the smallest factor of `c(m)`, until
`c(n) = c(m)` for some `n > m` starts a cycle. The sequence lists the
primes `P` for which every start `N > 1` ends in a cycle containing
`1`; `P = 3` is the ordinary Collatz problem.

Conjecture (verbatim in the entry): "All terms are as yet only
conjectures." `main` states that each listed term `P` has the defining
property: every start `N ≥ 2` reaches `1`.

## Encoding

* `F` is `Nat.minFac m`; for `m = 1` the entry's convention is
  `1 * P + 1` (e.g. `1 * 29 + 1 = 30`, `30 / 30 = 1` in the `P = 29`
  example), so `m ≤ 1` is grouped with the `F > P` branch.
* Reaching a cycle containing `1` is equivalent to reaching `1` itself
  (`1 → P+1 → ... → 1`).
* The conjectural list from the entry's data: `{3, 5, 7, 29, 41, 79}`.
-/

namespace OMA.S_oeis_a058047

/-- The generalized Collatz map with prime parameter `P`:
`m * P + 1` if `m ≤ 1` or `P < Nat.minFac m`, else `m / Nat.minFac m`. -/
def gc (P m : ℕ) : ℕ := if m ≤ 1 ∨ P < Nat.minFac m then m * P + 1 else m / Nat.minFac m

/-- The conjecture in A058047: for each listed prime `P`, every orbit
of `gc P` started at `N ≥ 2` reaches `1`. -/
theorem main : ∀ p ∈ ({3, 5, 7, 29, 41, 79} : Finset ℕ),
    ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, Nat.iterate (gc p) k N = 1 := by
  sorry

end OMA.S_oeis_a058047
