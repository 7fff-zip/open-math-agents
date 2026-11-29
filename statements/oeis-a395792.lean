import Mathlib

/-!
# OEIS A395792: k with k - 3, k + 3 prime and gcd(k, sigma(k)) prime

Source: https://oeis.org/A395792
Credit: Sudharsan Rajendiran

A395792 lists the numbers `k` such that `k - 3` and `k + 3` are prime and `gcd(k, sigma(k))` is prime
(terms 10, 14, 20, 26, 34, 70, ...). Aied Sulaiman (May 2026) notes that most computed terms satisfy
`gcd(k, sigma(k)) = 2` and conjectures that this holds with natural density 1 within the sequence.
We state this: the proportion of terms `k <= N` with `gcd(k, sigma(k)) = 2` among all terms `k <= N`
tends to `1` as `N -> oo`.

Conventions: `sigma k = ∑ d ∈ k.divisors, d`; `k - 3` is natural subtraction, and `(k - 3).Prime`
forces `k >= 5`. Counts are `Set.ncard` of finite sets; the ratio is taken in `ℝ` (it is `0/0 = 0`
for `N < 10`, which does not affect the limit).
-/

namespace OMA.S_oeis_a395792

/-- The sum of divisors of `k`. -/
def sigma (k : ℕ) : ℕ := ∑ d ∈ k.divisors, d

/-- `k` belongs to A395792. -/
def InSeq (k : ℕ) : Prop := (k - 3).Prime ∧ (k + 3).Prime ∧ (Nat.gcd k (sigma k)).Prime

theorem main :
    Filter.Tendsto
      (fun N : ℕ => (({k : ℕ | k ≤ N ∧ InSeq k ∧ Nat.gcd k (sigma k) = 2}.ncard : ℕ) : ℝ) /
        ({k : ℕ | k ≤ N ∧ InSeq k}.ncard : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a395792
