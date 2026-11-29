import Mathlib

/-!
# A172333: Numbers m such that m and m+22 have the same sum of divisors.

Source: https://oeis.org/A172333
Credit: @luciusacarr

The entry (data 57, 85, 213, 224, 354, ...) records the claim (Tomohiro Yamada, Oct 03 2018):
If 3*k-1 and 14*k-1 are both prime with k>1, then n = 28*(3*k-1) belongs to this sequence.
The number of such integers n <= x would be asymptotically c*x/(log x)^2 for some constant
c > 0 from the Hardy-Littlewood conjecture D in Partitio Numerorum.

Reading of the source:
* A term is a positive integer m with sigma(m) = sigma(m + 22).
* First claim: for every k > 1 with 3k - 1 and 14k - 1 both prime, 28(3k - 1) is a term.
* Second claim (conditional): the Hardy-Littlewood prediction for the pair of linear forms
  3k - 1, 14k - 1 is that K(y) = #{2 <= k <= y : 3k - 1 and 14k - 1 prime} is asymptotic to
  C * y / (log y)^2 for some constant C > 0. This is taken as the hypothesis (asymptotic
  equivalence written as convergence of the ratio K(y) / (y / (log y)^2) to C). The conclusion:
  N(x) = #{n <= x : n = 28(3k - 1) for some k > 1 with 3k - 1, 14k - 1 prime} satisfies
  N(x) / (x / (log x)^2) -> c for some constant c > 0.
-/

namespace OMA.S_oeis_a172333

/-- `m` is a term: `m ≥ 1` and `m`, `m + 22` have the same sum of divisors. -/
def IsTerm (m : ℕ) : Prop := 0 < m ∧ ArithmeticFunction.sigma 1 m = ArithmeticFunction.sigma 1 (m + 22)

/-- The pair of linear forms in the comment: `3k - 1` and `14k - 1` both prime. -/
def Pair (k : ℕ) : Prop := (3 * k - 1).Prime ∧ (14 * k - 1).Prime

open Classical in
/-- Number of `k` with `2 ≤ k ≤ y` and `3k - 1`, `14k - 1` both prime. -/
noncomputable def K (y : ℕ) : ℕ := ((Finset.Icc 2 y).filter Pair).card

open Classical in
/-- Number of integers `n ≤ x` of the form `n = 28(3k-1)` with `k > 1` and `3k-1`, `14k-1` prime. -/
noncomputable def N (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun n => ∃ k, 1 < k ∧ Pair k ∧ n = 28 * (3 * k - 1))).card

theorem main : (∀ k : ℕ, 1 < k → Pair k → IsTerm (28 * (3 * k - 1))) ∧
    ((∃ C : ℝ, 0 < C ∧
      Filter.Tendsto (fun y : ℕ => (K y : ℝ) / ((y : ℝ) / Real.log y ^ 2)) Filter.atTop
        (nhds C)) →
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto (fun x : ℕ => (N x : ℝ) / ((x : ℝ) / Real.log x ^ 2)) Filter.atTop
        (nhds c)) := by
  sorry

end OMA.S_oeis_a172333
