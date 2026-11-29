import Mathlib

/-!
# OEIS A357388: Numbers k with A071626(k) < A071626(k+1)

Source: https://oeis.org/A357388
Credit: Sudharsan Rajendiran

A071626(n) is the number of distinct exponents in the prime factorization of `n!`. A357388 lists
the numbers `k ≥ 1` with `A071626(k) < A071626(k+1)`, and A357390 lists the numbers `k ≥ 1` with
`A071626(k) > A071626(k+1)`. The entry conjectures that A357388 has an asymptotic density
`0.028...`, which is the same as the asymptotic density of A357390.

Conventions: the asymptotic density of a set `S` of positive integers is the limit of
`#{k ∈ S : 1 ≤ k ≤ N} / N` as `N → ∞`; `0.028...` is read as a value `d` with
`0.028 ≤ d < 0.029`.
-/

namespace OMA.S_oeis_a357388

/-- A071626(n): the number of distinct exponents in the prime factorization of `n!`. -/
def A071626 (n : ℕ) : ℕ :=
  ((n.factorial).primeFactors.image (fun p => (n.factorial).factorization p)).card

/-- The terms of A357388: `k ≥ 1` with `A071626(k) < A071626(k+1)`. -/
def S : Set ℕ := {k | 1 ≤ k ∧ A071626 k < A071626 (k + 1)}

/-- The terms of A357390: `k ≥ 1` with `A071626(k) > A071626(k+1)`. -/
def T : Set ℕ := {k | 1 ≤ k ∧ A071626 (k + 1) < A071626 k}

/-- The proportion of `1, ..., N` lying in a set `U`. -/
noncomputable def ratio (U : Set ℕ) (N : ℕ) : ℝ :=
  ({k | k ∈ U ∧ k ≤ N}.ncard : ℝ) / N

/-- Conjecture: A357388 and A357390 have the same asymptotic density `d = 0.028...`. -/
theorem main :
    ∃ d : ℝ, 0.028 ≤ d ∧ d < 0.029 ∧
      Filter.Tendsto (ratio S) Filter.atTop (nhds d) ∧
      Filter.Tendsto (ratio T) Filter.atTop (nhds d) := by
  sorry

end OMA.S_oeis_a357388
