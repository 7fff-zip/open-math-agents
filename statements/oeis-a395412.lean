import Mathlib

/-!
# OEIS A395412: primes of the form d + P(n)/d

Source: https://oeis.org/A395412
Credit: @max-otc

a(n) is the number of squarefree d < prime(n) (d = A005117(k)) such that P(n)/d + d is prime, where P(n) is the n-th primorial. Offset is 1.
Stated here is the conjunction of both conjectures: a(n) ≠ 0 for all n ≥ 1, and the sum of a(n) over n ≤ N divided by the sum of log(prime(n)) over n ≤ N tends to 6*exp(gamma)/Pi^2 as N tends to infinity.
Conventions: prime n = Nat.nth Nat.Prime (n-1), so prime 1 = 2. Every squarefree d < prime(n) divides P(n), so natural-number division is exact.
-/

namespace OMA.S_oeis_a395412

/-- The n-th prime, with prime 1 = 2. -/
noncomputable def pr (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The n-th primorial: the product of the first n primes. -/
noncomputable def primorial' (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- A395412: number of squarefree d < prime(n) with primorial(n)/d + d prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range (pr n)).filter (fun d => Squarefree d ∧ Nat.Prime (primorial' n / d + d))).card

theorem main :
    (∀ n : ℕ, 1 ≤ n → a n ≠ 0) ∧
    Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (a n : ℝ)) /
        (∑ n ∈ Finset.Icc 1 N, Real.log (pr n : ℝ)))
      Filter.atTop
      (nhds (6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2)) := by
  sorry

end OMA.S_oeis_a395412
