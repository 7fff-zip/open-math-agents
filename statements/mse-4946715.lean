import Mathlib

/-!
# A divergent trajectory for the 837n + 1 map

Source: https://math.stackexchange.com/questions/4946715
Credit: @jarrettbranch

For the Collatz-type map `n → 837n + 1` (odd `n`), `n → n/2` (even `n`), the question asks for the
simplest argument *that there is a Collatz sequence with a starting number that goes off to
infinity*.

Conventions:
* The trajectory of `n` is `f^[j] n`, `j ≥ 0`, on positive integers. "Goes off to infinity" is
  stated as: the trajectory is unbounded. (A trajectory is either eventually periodic, hence
  bounded, or takes infinitely many distinct values; so unbounded is the same as not eventually
  periodic.)
* `main` states that some positive starting value has an unbounded trajectory.
-/

namespace OMA.S_mse_4946715

/-- The `837n + 1` map. -/
def f (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 837 * n + 1

/-- Some trajectory of the `837n + 1` map is unbounded. -/
theorem main : ∃ n : ℕ, 0 < n ∧ ∀ M : ℕ, ∃ j : ℕ, M < f^[j] n := by
  sorry

end OMA.S_mse_4946715
