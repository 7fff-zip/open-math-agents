import Mathlib

/-!
# MO 479729: log-concavity of partitions into exactly k parts

Source: https://mathoverflow.net/questions/479729
Credit: Sudharsan Rajendiran

Let `p(n,k)` be the number of partitions of `n` into exactly `k` positive parts. Zhi-Wei Sun asks
whether `p(n,k)^2 > p(n,k-1) p(n,k+1)` holds whenever `1 ≤ k ≤ n - 26`, and conjectures that it
does (verified for `27 ≤ n ≤ 100`); in particular `(p(n,k))_{1 ≤ k ≤ n-26}` would be log-concave
for every `n ≥ 27`. We state the inequality for all `n ≥ 27` and `1 ≤ k ≤ n - 26` (for `n < 27`
the range of `k` is empty).

Conventions: `p(n,k)` is the number of `Nat.Partition n` whose multiset of parts has `k` elements.
-/

namespace OMA.S_mo_479729

/-- `p(n,k)`: the number of partitions of `n` into exactly `k` positive parts. -/
def p (n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun q : Nat.Partition n => Multiset.card q.parts = k)).card

theorem main :
    ∀ n k : ℕ, 27 ≤ n → 1 ≤ k → k ≤ n - 26 →
      p n (k - 1) * p n (k + 1) < p n k ^ 2 := by
  sorry

end OMA.S_mo_479729
