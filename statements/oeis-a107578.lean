import Mathlib

/-!
# OEIS A107578: Prime index of the upper end of the n-th maximal prime gap

Source: https://oeis.org/A107578
Credit: Sudharsan Rajendiran

A107578(n) is the prime index (`pi(p)`) of A000101(n), the upper end of the n-th record (maximal)
gap between consecutive primes: 2, 3, 5, 10, 25, 31, 100, ... Alexei Kourbatov conjectured
(Jan 18 2019) that `log a(n) ~ n/2`.

Conventions: `p k = Nat.nth Nat.Prime k` is the prime with 0-based index `k` (so `p 0 = 2`), and
`gap k = p (k+1) - p k`. Index `k` is a record when `gap j < gap k` for all `j < k`; the n-th record
(n ≥ 1, 0-based `Nat.nth` index `n - 1`) has lower end `p k` and upper end `p (k+1)`, whose
1-based prime index is `k + 2`. There are infinitely many records since prime gaps are unbounded.
The asymptotic is `Asymptotics.IsEquivalent Filter.atTop` over `ℝ`.
-/

namespace OMA.S_oeis_a107578

/-- The gap between the primes with 0-based indices `k + 1` and `k`. -/
noncomputable def gap (k : ℕ) : ℕ := Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k

/-- Index `k` starts a record (maximal) prime gap. -/
def IsRecord (k : ℕ) : Prop := ∀ j < k, gap j < gap k

/-- A107578(n): the 1-based prime index of the upper end of the n-th record prime gap (n ≥ 1). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1) + 2

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => Real.log (a n)) (fun n : ℕ => (n : ℝ) / 2) := by
  sorry

end OMA.S_oeis_a107578
