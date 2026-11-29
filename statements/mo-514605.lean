import Mathlib

/-!
# Ratios of consecutive Collatz record breakers

Source: https://mathoverflow.net/questions/514605
Credit: @jarrettbranch

For the shortcut Collatz map `f(n) = n/2` (even `n`), `(3n+1)/2` (odd `n`), let `T(n)` be the total
stopping time (steps to reach `1`), and let `R_1 < R_2 < ⋯` be the record breakers (left-to-right
maxima of `T`). From computations up to `10^8` the asker states: *Conjecture.
lim_{k→∞} R_{k+1}/R_k = 4/3* (or, more weakly, convergence in probability, not formalized).

Conventions:
* `T n` is the least `j` with `f^[j] n = 1` (`sInf`, so `0` if there is none; this only matters if
  the Collatz conjecture fails).
* `n ≥ 1` is a record breaker when `T m < T n` for every `1 ≤ m < n` (this is the recursive
  definition `R_{k+1} = min{n > R_k : T(n) > T(R_k)}`); `R k` is the `k`-th one, from `k = 0`.
  Finitely many initial terms do not affect the limit.
* `main` states the conjecture.
-/

namespace OMA.S_mo_514605

open Filter Topology

/-- The shortcut Collatz map. -/
def f (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The total stopping time. -/
noncomputable def T (n : ℕ) : ℕ := sInf {j | f^[j] n = 1}

/-- `n` is a record breaker. -/
def IsRecord (n : ℕ) : Prop := 1 ≤ n ∧ ∀ m, 1 ≤ m → m < n → T m < T n

/-- The `k`-th record breaker. -/
noncomputable def R (k : ℕ) : ℕ := Nat.nth IsRecord k

/-- The conjecture of mo-514605. -/
theorem main : Tendsto (fun k : ℕ => (R (k + 1) : ℝ) / R k) atTop (𝓝 (4 / 3)) := by
  sorry

end OMA.S_mo_514605
