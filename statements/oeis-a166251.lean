import Mathlib

/-!
# OEIS A166251: isolated primes

Source: https://oeis.org/A166251
Credit: Sudharsan Rajendiran

A prime `p >= 5` lies in an interval `(2 p_k, 2 p_(k+1))`, where `p_k` is the `k`-th prime; `p` is
isolated if this interval contains no other prime. A166251 (offset 1) lists the isolated primes
`5, 7, 23, 37, 79, ...`. Peter Munn conjectured (Jun 01 2023) that `a(n)/A000040(n)` is asymptotic
to 9, i.e. `a(n)/prime(n) -> 9`.

Conventions: primes are enumerated 0-indexed by `Nat.nth Nat.Prime`, so A000040(n) is
`Nat.nth Nat.Prime (n - 1)` and `a n = Nat.nth IsIsolated (n - 1)`. The primes 2 and 3 never satisfy
`IsIsolated` since `2 * 2 > 3`.
-/

namespace OMA.S_oeis_a166251

/-- `p` is an isolated prime: for some consecutive primes `q < q'`, `2q < p < 2q'` and `p` is the only
prime in the open interval `(2q, 2q')`. -/
def IsIsolated (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, 2 * Nat.nth Nat.Prime k < p ∧ p < 2 * Nat.nth Nat.Prime (k + 1) ∧
    ∀ q : ℕ, q.Prime → 2 * Nat.nth Nat.Prime k < q → q < 2 * Nat.nth Nat.Prime (k + 1) → q = p

/-- A166251(n) for `n >= 1`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsIsolated (n - 1)

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (Nat.nth Nat.Prime (n - 1) : ℝ)) Filter.atTop
      (nhds 9) := by
  sorry

end OMA.S_oeis_a166251
