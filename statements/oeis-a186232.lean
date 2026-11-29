import Mathlib

/-!
# OEIS A186232: row sums of A185249 have the same n^2-th root growth constant as A343032

Source: https://oeis.org/A186232
Credit: Sudharsan Rajendiran

A186232(n) (offset 0) is the n-th row sum of the triangle A185249, where
`T(n, k) = Product_{1 <= i <= j <= k} (n - k + i + j)/(i + j)` if `n - k` is even and `0` otherwise
(`0 <= k <= n`), the formula of the entry A185249 (Hadjicostas, Sep 2019, matching all its data).
Vaclav Kotesovec observed (Aug 2023) that `a(n)^(1/n^2)` tends to `1.1130228...` and conjectured that
the constant is the same as in A343032, the row sums
`b(n) = Sum_{k=0..n} Product_{1 <= i <= j <= k} (n - k + i + j - 1)/(i + j - 1)` of A073165, for which
the entry A343032 gives `lim b(n)^(1/n^2) = 1.1130228557...`.

We state the conjecture as: there is a real `L` such that both `a(n)^(1/n^2)` and `b(n)^(1/n^2)`
tend to `L` (the existence of both limits is part of the claim, as in the entries).

Conventions: the products are computed in `ℚ` and cast to `ℝ`; the power is the real power
`x ^ (1 / n^2)` (at `n = 0` the exponent is `0`, which does not affect the limit).
-/

namespace OMA.S_oeis_a186232

/-- A185249(n, k). -/
def T (n k : ℕ) : ℚ :=
  if (n - k) % 2 = 0 then
    ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc i k, (((n - k : ℕ) : ℚ) + i + j) / (i + j)
  else 0

/-- A186232(n): the row sums of A185249. -/
def a (n : ℕ) : ℚ := ∑ k ∈ Finset.range (n + 1), T n k

/-- A343032(n): the row sums of A073165. -/
def b (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc i k, (((n - k : ℕ) : ℚ) + i + j - 1) / (i + j - 1)

theorem main : ∃ L : ℝ,
    Filter.Tendsto (fun n : ℕ => ((a n : ℚ) : ℝ) ^ ((1 : ℝ) / (n : ℝ) ^ 2)) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun n : ℕ => ((b n : ℚ) : ℝ) ^ ((1 : ℝ) / (n : ℝ) ^ 2)) Filter.atTop
        (nhds L) := by
  sorry

end OMA.S_oeis_a186232
