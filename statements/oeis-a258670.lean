import Mathlib

namespace OMA.S_oeis_a258670

/-- Number of partitions of `m` into positive integer parts that are at most `n`. -/
noncomputable def partitionsAtMost (n m : ℕ) : ℕ :=
  Fintype.card { p : Nat.Partition m // ∀ x ∈ p.parts, x ≤ n }

/-- OEIS A258670: number of partitions of `(2*n)!` into parts that are at most `n`. -/
noncomputable def a258670 (n : ℕ) : ℕ :=
  partitionsAtMost n (Nat.factorial (2 * n))

/-- OEIS A258670 (Vaclav Kotesovec):
(1) If `f(n) >= Omega(n^4)`, then the number of partitions of `f(n)` into parts at most `n`
    is asymptotic to `f(n)^(n - 1) / (n! * (n - 1)!)`.
(2) In particular, `a258670(n) ~ (2*n)!^(n - 1) / (n! * (n - 1)!)`. -/
theorem main :
    (∀ (f : ℕ → ℕ), (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c * (n : ℝ) ^ 4 ≤ (f n : ℝ)) →
      Filter.Tendsto
        (fun n => (partitionsAtMost n (f n) : ℝ) /
          (((f n : ℝ) ^ (n - 1)) / ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ))))
        Filter.atTop (nhds 1)) ∧
    Filter.Tendsto
      (fun n => (a258670 n : ℝ) /
        (((Nat.factorial (2 * n) : ℝ) ^ (n - 1)) /
          ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ))))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a258670
