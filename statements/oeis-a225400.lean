import Mathlib

/-!
# OEIS A225400: first occurrence of n in A225399

Source: https://oeis.org/A225400
Credit: Sudharsan Rajendiran

A225399(m) is the number of triangular numbers `t` with `1 < t < T(m)` dividing the triangular
number `T(m) = m(m+1)/2`, and A225400(n) is the first index `m` with A225399(m) = n, or -1 if
there is none. The entry conjectures that `a(n) ≥ 0` for all `n ≥ 0`, i.e. every `n` occurs as a
value of A225399. We state this: for every `n` there is an `m` with A225399(m) = n. (The entry's
further conditional formula relating `a(n)` to A076983 is not included.)

Conventions: the triangular numbers strictly between `1` and `T(m)` are exactly `T(k)` for
`2 ≤ k < m` (the map `k ↦ T(k)` is strictly increasing), so A225399(m) is the number of
`k ∈ (1, m)` with `T(k) ∣ T(m)`.
-/

namespace OMA.S_oeis_a225400

/-- The triangular number `T(k) = k(k+1)/2`. -/
def tri (k : ℕ) : ℕ := k * (k + 1) / 2

/-- A225399(m): the number of nontrivial triangular numbers dividing `T(m)`. -/
def A225399 (m : ℕ) : ℕ :=
  ((Finset.Ioo 1 m).filter (fun k => tri k ∣ tri m)).card

theorem main : ∀ n : ℕ, ∃ m : ℕ, A225399 m = n := by
  sorry

end OMA.S_oeis_a225400
