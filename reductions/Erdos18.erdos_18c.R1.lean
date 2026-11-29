import FormalConjectures.ErdosProblems.«18»

-- Reduction Erdos18.erdos_18c.R1 of Erdős Problem 18c
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-ℕ binary-logarithm divisor-sum reduction of Erdős Problem 18c

Using `2 ^ (Nat.log 2 n) ≤ n` and `Real.log 2 > 1 / 2`, we have `Nat.log 2 n ≤ 2 * Real.log n`, so
a polynomial bound `B.card ≤ (Nat.log 2 n) ^ k` yields `practicalH (n!) < (Real.log n) ^ (k + 1)`
for all sufficiently large `n` (and conversely via `Real.log n ≤ Nat.log 2 n + 1`). Together with
direct `Finset.sup`/`sInf`/`subsetSums` elimination, this reduces Erdős Problem 18c losslessly to
a pure-`ℕ` statement with no `ℝ`, `Real.log`, `Real.rpow`, `practicalH`, or `Filter`.
-/

namespace OMA.R_Erdos18_erdos_18c_R1

/-- Bridge: `practicalH` unpacking and `Nat.log 2 n ≤ 2 * Real.log n` comparison reduce
`∃ C > 0, ∀ᶠ n, practicalH (n!) < (log n) ^ C` to pure-`ℕ` divisor-subset sums of cardinality
`B.card ≤ (Nat.log 2 n) ^ k`. -/
def H1 : Prop :=
  (∃ k N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, 1 ≤ m → m ≤ n.factorial →
    ∃ B : Finset ℕ, (∀ d ∈ B, d ∣ n.factorial) ∧ ∑ d ∈ B, d = m ∧ B.card ≤ (Nat.log 2 n) ^ k) →
  ∃ C : ℝ, 0 < C ∧ Filter.Eventually
    (fun n : ℕ => (Erdos18.practicalH n.factorial : ℝ) < (Real.log n) ^ C) Filter.atTop

/-- Open core: there exist `k, N : ℕ` such that for all `n ≥ N`, every `1 ≤ m ≤ n!` is a sum of
distinct divisors `B` of `n!` with `B.card ≤ (Nat.log 2 n) ^ k`. -/
def H2 : Prop :=
  ∃ k N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, 1 ≤ m → m ≤ n.factorial →
    ∃ B : Finset ℕ, (∀ d ∈ B, d ∣ n.factorial) ∧ ∑ d ∈ B, d = m ∧ B.card ≤ (Nat.log 2 n) ^ k

theorem main : H1 → H2 → type_of% @Erdos18.erdos_18c :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos18_erdos_18c_R1
