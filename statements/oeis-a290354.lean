import Mathlib

/-!
# OEIS A290354: n-th term of the n-th Euler transform of 1 + x

Source: https://oeis.org/A290354
Credit: Sudharsan Rajendiran

a(n) is the n-th term of the n-th Euler transform of the sequence with g.f. `1 + x` (offset 0;
equivalently the number of unlabeled rooted trees with exactly n leaves, all in level n).
Vaclav Kotesovec conjectured (Aug 14 2017) that `a(n) ~ c * 2^n * n^(n-4/3) / Pi^n` with
`c = 4.4923...`. We state: there is a constant c with `4.4923 <= c < 4.4924` for which the
asymptotic equivalence holds.

Conventions: the Euler transform of `s` is the sequence `b` with
`Sum_n b(n) x^n = Prod_{k >= 1} (1 - x^k)^(-s(k))`, computed by the standard recurrence
`b(0) = 1`, `b(m) = (1/m) Sum_{k=1..m} c(k) b(m-k)` with `c(k) = Sum_{d | k} d * s(d)`, over `ℚ`
(the values are integers). The 0-th transform is `1 + x` itself, i.e. `1, 1, 0, 0, ...`.
-/

namespace OMA.S_oeis_a290354

/-- `c(k) = Sum_{d | k} d * s(d)`. -/
def cc (s : ℕ → ℚ) (k : ℕ) : ℚ := ∑ d ∈ k.divisors, (d : ℚ) * s d

/-- The first `N + 1` terms `b(0), ..., b(N)` of the Euler transform of `s`. -/
def etab (s : ℕ → ℚ) : ℕ → List ℚ
  | 0 => [1]
  | (N + 1) =>
    etab s N ++ [(∑ k ∈ Finset.range (N + 1), cc s (k + 1) * (etab s N).getD (N - k) 0) / (N + 1)]

/-- The Euler transform of `s`. -/
def euler (s : ℕ → ℚ) (n : ℕ) : ℚ := (etab s n).getD n 0

/-- The m-th Euler transform of the sequence with g.f. `1 + x`. -/
def T : ℕ → ℕ → ℚ
  | 0 => fun k => if k ≤ 1 then 1 else 0
  | (m + 1) => euler (T m)

/-- A290354(n) = the n-th term of the n-th Euler transform of `1 + x`. -/
def a (n : ℕ) : ℚ := T n n

theorem main : ∃ c : ℝ, 4.4923 ≤ c ∧ c < 4.4924 ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => ((a n : ℚ) : ℝ))
      (fun n : ℕ => c * 2 ^ n * (n : ℝ) ^ ((n : ℝ) - 4 / 3) / Real.pi ^ n) := by
  sorry

end OMA.S_oeis_a290354
