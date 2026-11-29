import Mathlib

/-!
# OEIS A215561: late-growing permutations of k copies of 1..n

Source: https://oeis.org/A215561
Credit: Sudharsan Rajendiran

A215561 is the square array `A(n,k)` (n, k ≥ 0) counting the permutations of the multiset with
`k` indistinguishable copies of each of `1..n` such that every partial sum is at most the same
partial sum averaged over all such permutations. Vaclav Kotesovec conjectured (Sep 07 2016) that
row `r > 1` is asymptotic to `c(r) * r^(r*k) / (Pi^((r-1)/2) * k^((r+1)/2))` for some constants
`c(r)`, where row `r` is the sequence `k ↦ A(r,k)` (this matches the data: row 2 is the Catalan
numbers, with `c(2) = 1`).

Conventions: a permutation of the multiset is a word `w : Fin (n * k) → Fin n` in which every
letter occurs exactly `k` times; the letter `i : Fin n` stands for the value `i + 1`. The average of
the sum of the first `j` entries over all permutations is `j * (n + 1) / 2`, so the condition is
`2 * (sum of the first j values) ≤ j * (n + 1)` for every `j ≤ n * k`. The asymptotic is
`Asymptotics.IsEquivalent` along `Filter.atTop` in `k`, for some real constant `c`, with real
powers via `Real.rpow`.
-/

namespace OMA.S_oeis_a215561

/-- The sum of the values (letter `i` has value `i + 1`) of the first `j` entries of `w`. -/
def prefixSum {n m : ℕ} (w : Fin m → Fin n) (j : ℕ) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin m => t.val < j), ((w t : ℕ) + 1)

open Classical in
/-- A215561(n,k): the number of words of length `n * k` over `Fin n` using every letter exactly
`k` times whose every partial sum is at most the corresponding average partial sum. -/
noncomputable def A (n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin (n * k) → Fin n =>
    (∀ i : Fin n, (Finset.univ.filter (fun t => w t = i)).card = k) ∧
      ∀ j : ℕ, j ≤ n * k → 2 * prefixSum w j ≤ j * (n + 1))).card

theorem main :
    ∀ r : ℕ, 1 < r → ∃ c : ℝ,
      Asymptotics.IsEquivalent Filter.atTop (fun k : ℕ => (A r k : ℝ))
        (fun k : ℕ => c * (r : ℝ) ^ (r * k) /
          (Real.pi ^ (((r : ℝ) - 1) / 2) * (k : ℝ) ^ (((r : ℝ) + 1) / 2))) := by
  sorry

end OMA.S_oeis_a215561
