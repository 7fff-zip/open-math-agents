import Mathlib

/-!
# OEIS A402157: Numbers k with A061026(k) < A034694(k)

Source: https://oeis.org/A402157
Credit: Sudharsan Rajendiran

A061026(k) is the smallest `m` with `k ∣ phi(m)`, and A034694(k) is the smallest prime
`≡ 1 (mod k)`. A402157 lists the `k ≥ 1` with A061026(k) < A034694(k). Erdős conjectured that
A034694(k)/A061026(k) tends to infinity for almost all `k` (Erdős Problem 456), which, as the
entry notes, would imply that A402157 has asymptotic density `1`. We state Erdős's conjecture
together with this consequence.

Conventions: `m` ranges over positive integers in A061026 (since `phi(0) = 0`); the prime
condition is `p ≡ 1 [MOD k]`. A property holds for almost all `k` if the set of `k ≥ 1` where it
holds has natural density `1`; tending to infinity for almost all `k` is read as: for every real
`M`, the set of `k` with `A034694(k)/A061026(k) > M` has natural density `1`. The natural density
of a set `U` is the limit of `#{k ∈ U : 1 ≤ k ≤ N} / N`.
-/

namespace OMA.S_oeis_a402157

/-- A061026(k): the smallest positive `m` with `k ∣ phi(m)`. -/
noncomputable def A061026 (k : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ k ∣ Nat.totient m}

/-- A034694(k): the smallest prime `p ≡ 1 (mod k)`. -/
noncomputable def A034694 (k : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ p ≡ 1 [MOD k]}

/-- The proportion of `1, ..., N` lying in `U`. -/
noncomputable def ratio (U : Set ℕ) (N : ℕ) : ℝ :=
  ({k | k ∈ U ∧ 1 ≤ k ∧ k ≤ N}.ncard : ℝ) / N

/-- The terms of A402157. -/
def S : Set ℕ := {k | 1 ≤ k ∧ A061026 k < A034694 k}

/-- Erdős's conjecture, with its consequence that A402157 has asymptotic density `1`. -/
theorem main :
    (∀ M : ℝ, Filter.Tendsto
      (ratio {k | M < (A034694 k : ℝ) / A061026 k}) Filter.atTop (nhds 1)) ∧
    Filter.Tendsto (ratio S) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a402157
