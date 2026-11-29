import Mathlib

/-!
# OEIS A087646: first term of the first run of exactly n non-perfect-powers

Source: https://oeis.org/A087646
Credit: Sudharsan Rajendiran

A087646(n) is the first term of the first run of exactly `n` consecutive non-perfect-powers, and `0`
if there is no such run. The OEIS entry states that the zeros in its data (at
`n = 5, 13, 21, 28, 30, 33, 41, 43, 45`) are conjectured; they correspond to terms of A023057
(`6, 14, 22, 29, 31, 34, 42, 44, 46`, apparently not differences of adjacent perfect powers).

We state this conjecture: for each of these `n` there is no run of exactly `n` non-perfect-powers,
i.e. no perfect power `m` such that `m + n + 1` is a perfect power while `m + 1, ..., m + n` are not.

Conventions: perfect powers are as in A001597, numbers `a^b` with `a ≥ 1` and `b ≥ 2` (so `1` is a
perfect power and `0` is not considered). A run of exactly `n` non-perfect-powers is a maximal block
of `n` consecutive positive non-perfect-powers; since `1` is a perfect power, such a block is bounded
by perfect powers on both sides.
-/

namespace OMA.S_oeis_a087646

/-- `m` is a perfect power (A001597): `m = a^b` with `a ≥ 1` and `b ≥ 2`. -/
def IsPerfectPower (m : ℕ) : Prop := ∃ a b : ℕ, 1 ≤ a ∧ 2 ≤ b ∧ m = a ^ b

/-- There is a run of exactly `n` consecutive non-perfect-powers, `m + 1, ..., m + n`, bounded by the
perfect powers `m` and `m + n + 1`. -/
def HasRun (n : ℕ) : Prop :=
  ∃ m : ℕ, IsPerfectPower m ∧ IsPerfectPower (m + n + 1) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ n → ¬ IsPerfectPower (m + j)

theorem main :
    ∀ n ∈ ({5, 13, 21, 28, 30, 33, 41, 43, 45} : Finset ℕ), ¬ HasRun n := by
  sorry

end OMA.S_oeis_a087646
