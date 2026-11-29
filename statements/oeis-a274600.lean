import Mathlib

/-!
# OEIS A274600: coefficients in an asymptotic expansion of A002893

Source: https://oeis.org/A274600
Credit: Sudharsan Rajendiran

A002893(n) = Sum_{k=0..n} binomial(n,k)^2 binomial(2k,k), and A274600 gives the coefficients a(k) of
its asymptotic expansion A002893(n) ~ 3^(2n+3/2)/(4 Pi n) * Sum_{k >= 0} a(k)/(4n)^k
(1, -1, 1, 2, 7, 59, ...). Vaclav Kotesovec conjectured (Nov 2016) that
a(n) ~ (2/log 3)^n (n-1)! / (Pi sqrt 3).

Conventions: a sequence `c` is the coefficient sequence of the expansion iff for every K, the
difference between A002893(n) / (3^(2n+3/2)/(4 Pi n)) and Sum_{k<K} c(k)/(4n)^k is O(n^(-K)) as
n tends to infinity; this determines `c` uniquely. We state the conjecture for every such `c`.
-/

namespace OMA.S_oeis_a274600

/-- A002893(n) = Sum_{k=0..n} C(n,k)^2 C(2k,k). -/
def A002893 (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 * (2 * k).choose k

/-- `c` is the coefficient sequence of the asymptotic expansion of A002893. -/
def IsExpansion (c : ℕ → ℝ) : Prop :=
  ∀ K : ℕ, Asymptotics.IsBigO Filter.atTop
    (fun n : ℕ => (A002893 n : ℝ) / ((3 : ℝ) ^ ((2 : ℝ) * n + 3 / 2) / (4 * Real.pi * n)) -
      ∑ k ∈ Finset.range K, c k / (4 * (n : ℝ)) ^ k)
    (fun n : ℕ => 1 / (n : ℝ) ^ K)

theorem main : ∀ c : ℕ → ℝ, IsExpansion c →
    Asymptotics.IsEquivalent Filter.atTop c
      (fun n : ℕ => (2 / Real.log 3) ^ n * ((n - 1).factorial : ℝ) / (Real.pi * Real.sqrt 3)) := by
  sorry

end OMA.S_oeis_a274600
