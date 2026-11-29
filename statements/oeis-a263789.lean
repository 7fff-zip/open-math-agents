import Mathlib

/-!
# OEIS A263789: permutations of n with k cyclic valleys

Source: https://oeis.org/A263789
Credit: Sudharsan Rajendiran

A263789 is the triangle `T(n, k)` (`n ≥ 0`, `0 ≤ k ≤ floor(n/2)`) counting permutations of `n` elements
with exactly `k` valleys, considered cyclically. Vaclav Kotesovec conjectured (Oct 26 2015) that for each
fixed `k > 0`, column `k` is asymptotic to `n * 2^(n-2k) * k^(n-1)` as `n → ∞`.

Conventions: for `n ≥ 1` a permutation is `σ : Equiv.Perm (Fin n)`, read as the cyclic word
`σ 0, σ 1, ..., σ (n-1)`; position `i` is a cyclic valley when `σ (i - 1) > σ i < σ (i + 1)` with indices
modulo `n` (we use `Fin (m + 1)` with its modular arithmetic, `n = m + 1`). For `n = 0` the empty permutation
has no valleys, so `T(0, 0) = 1`. The power `2^(n-2k)` is taken in `ℝ` with an integer exponent.
-/

namespace OMA.S_oeis_a263789

/-- The number of permutations of `Fin (m + 1)` with exactly `k` cyclic valleys. -/
def cnt (m k : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) =>
    (Finset.univ.filter (fun i : Fin (m + 1) => σ i < σ (i - 1) ∧ σ i < σ (i + 1))).card = k)).card

/-- A263789: `T(n, k)`, the number of permutations of `n` elements with `k` cyclic valleys. -/
def T (n k : ℕ) : ℕ :=
  if n = 0 then (if k = 0 then 1 else 0) else cnt (n - 1) k

theorem main :
    ∀ k : ℕ, 0 < k →
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (T n k : ℝ))
        (fun n : ℕ => (n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 2 * k) * (k : ℝ) ^ (n - 1)) := by
  sorry

end OMA.S_oeis_a263789
