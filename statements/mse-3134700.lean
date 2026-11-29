import Mathlib

/-!
# An almost-Fibonacci relation for partitions into primes at prime arguments

Source: https://math.stackexchange.com/questions/3134700
Credit: @jarrettbranch

Let `a(n)` be the number of partitions of `n` into prime parts (OEIS A000607) and `p_n` the `n`-th
prime. The asker observes `a(p_n) ≈ a(p_{n-2}) + a(p_{n-1})` and conjectures the asymptotic relation
`log a(p_n) ∼ log (a(p_{n-2}) + a(p_{n-1}))`, asking whether it can be proved.

Conventions:
* `a n` counts the partitions of `n` all of whose parts are prime.
* `p_n = Nat.nth Nat.Prime n` (from `n = 0`); the relation is stated with indices `n, n+1, n+2`.
* `∼` means the ratio tends to `1`. `log` is the natural logarithm.
-/

namespace OMA.S_mse_3134700

open Filter Topology

/-- The number of partitions of `n` into prime parts. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter fun π => ∀ i ∈ π.parts, i.Prime).card

/-- The conjectured asymptotic relation of mse-3134700. -/
theorem main : Tendsto (fun n : ℕ => Real.log (a (Nat.nth Nat.Prime (n + 2))) /
    Real.log ((a (Nat.nth Nat.Prime n) + a (Nat.nth Nat.Prime (n + 1)) : ℕ))) atTop (𝓝 1) := by
  sorry

end OMA.S_mse_3134700
