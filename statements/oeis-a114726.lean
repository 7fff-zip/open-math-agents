import Mathlib

/-!
# OEIS A114726: Fixed points of permutation A114650

Source: https://oeis.org/A114726
Credit: Sudharsan Rajendiran

A114650 is defined by `b(1) = 1` and, for `n > 1`, `b(n)` is the smallest positive integer not among
`b(1), ..., b(n-1)` such that `floor(log(b(n))) ≠ floor(log(b(n-1)))` (natural logarithm).
A114726 lists, in increasing order, the fixed points `n ≥ 1` with `b(n) = n`. The entry conjectures
that the sequence is infinite and that `a(n+1)/a(n) → e`. We state both, as a conjunction.

Conventions: `tab N = [b 1, ..., b (N+1)]` is built by structural recursion, each new term being the
`sInf` of the admissible candidates (this set is always nonempty, since the numbers outside
the current log-band that are not yet used are infinitely many).
`b n = (tab (n - 1)).getD (n - 1) 0` for `n ≥ 1`; `a k = Nat.nth (fun n => 1 ≤ n ∧ b n = n) (k - 1)`.
-/

namespace OMA.S_oeis_a114726

/-- `tab N = [b 1, ..., b (N+1)]` for the permutation A114650. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => [1]
  | N + 1 =>
    let t := tab N
    t ++ [sInf {m : ℕ | 0 < m ∧ m ∉ t ∧
      ⌊Real.log (m : ℝ)⌋ ≠ ⌊Real.log ((t.getD N 0 : ℕ) : ℝ)⌋}]

/-- A114650(n) for `n ≥ 1`. -/
noncomputable def b (n : ℕ) : ℕ := (tab (n - 1)).getD (n - 1) 0

/-- The set of fixed points `n ≥ 1` of A114650. -/
def fixedPts : Set ℕ := {n : ℕ | 1 ≤ n ∧ b n = n}

/-- A114726(k): the `k`-th fixed point of A114650 (offset 1). -/
noncomputable def a (k : ℕ) : ℕ := Nat.nth (fun n => n ∈ fixedPts) (k - 1)

theorem main :
    fixedPts.Infinite ∧
      Filter.Tendsto (fun k : ℕ => (a (k + 1) : ℝ) / (a k : ℝ)) Filter.atTop
        (nhds (Real.exp 1)) := by
  sorry

end OMA.S_oeis_a114726
