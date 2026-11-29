import Mathlib

/-!
# How often is the sum of primes up to √n equal to π(n)?

Source: https://mathoverflow.net/questions/429783
Credit: @jarrettbranch

Let `S(n) = Σ_{p ≤ √n} p` (over primes); it is known that `S(n) ∼ π(n)` and that `S(n) = π(n)` for
infinitely many `n`. With `τ(n)` the number of `x ≤ n` with `S(x) = π(x)`, the question: *is
provable that lim τ(n)/n = 0?*

Conventions:
* `p ≤ √x` is `p^2 ≤ x`; `x` ranges over `1, …, n`.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_429783

open Filter Topology

/-- `S(x) = Σ_{p prime, p^2 ≤ x} p`. -/
def S (x : ℕ) : ℕ := ∑ p ∈ (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p ^ 2 ≤ x), p

/-- `τ(n)`. -/
def tau (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter fun x => S x = Nat.primeCounting x).card

/-- The question of mo-429783, in the affirmative. -/
theorem main : Tendsto (fun n : ℕ => (tau n : ℝ) / n) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_429783
