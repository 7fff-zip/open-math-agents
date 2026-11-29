import Mathlib

/-!
# The convolution inverse of an Eulerian-polynomial coefficient sequence alternates

Source: https://mathoverflow.net/questions/128835
Credit: @jarrettbranch

Define `A(n, n) = 1` and `A(n, k) = 2 Σ_{l=1}^{k+1} C(2n+1, 2l) A(n-l, k+1-l)` for `0 ≤ k < n` (so
that `A_{2n+1}(x) = Σ_k A(n, k) x^{n-k} (x-1)^{2k}` for the Eulerian polynomial), and let `B(n, ·)`
be the convolution inverse: `Σ_{k=0}^m A(n, k) B(n, m-k) = [m = 0]`. The asker would like to prove
that *`B(n, k)` is alternating for fixed `n`, i.e. `B(n, k) · (-1)^k > 0` for `0 ≤ k ≤ n`*.

Conventions:
* `A n k = 0` for `k > n` (the sequence is only defined for `k ≤ n`), so the convolution identity is
  the inverse of the polynomial `Σ_k A(n, k) t^k` as a power series.
* `B(n, ·)` is any rational sequence with the convolution identity (it is unique, since
  `A(n, 0) ≠ 0`). `main` states the alternation.
-/

namespace OMA.S_mo_128835

/-- The double sequence `A(n, k)`. -/
def A (n k : ℕ) : ℤ :=
  if h : k < n then
    2 * ∑ l : Fin (k + 1), ((2 * n + 1).choose (2 * (l + 1)) : ℤ) * A (n - (l + 1)) (k - l)
  else if k = n then 1 else 0
termination_by n
decreasing_by omega

/-- The alternation conjecture of mo-128835. -/
theorem main : ∀ (n : ℕ) (B : ℕ → ℚ),
    (∀ m, ∑ k ∈ Finset.range (m + 1), (A n k : ℚ) * B (m - k) = if m = 0 then 1 else 0) →
    ∀ k ≤ n, 0 < B k * (-1) ^ k := by
  sorry

end OMA.S_mo_128835
