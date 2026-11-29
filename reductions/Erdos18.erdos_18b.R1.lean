import FormalConjectures.ErdosProblems.«18»

-- Reduction Erdos18.erdos_18b.R1 of Erdős Problem 18b
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-ℕ divisor-sum cardinality reduction of Erdős Problem 18b

By `Finset.exists_mem_eq_sup` on the nonempty interval `[1, n!]` and direct unpacking of `subsetSums`,
`practicalH (n!) ^ k < n` holds whenever every `m ∈ [1, n!]` is the sum of a finite set `B` of
divisors of `n!` satisfying `B.card ^ k < n`. Quantifying over integer exponents `k ≥ 1`
(corresponding to `ε = 1 / k`) eliminates `practicalH`, `Finset.sup`, `sInf`, `subsetSums`,
`Real.rpow`, `ℝ`, and `Filter.atTop` losslessly.
-/

namespace OMA.R_Erdos18_erdos_18b_R1

/-- Bridge: `Finset.sup`/`sInf`/`subsetSums` elimination and `ε = 1 / k` power comparison reduce
`practicalH (n!) < n ^ ε` to pure-`ℕ` divisor-subset sums of cardinality `B.card ^ k < n`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, 1 ≤ m → m ≤ n.factorial →
    ∃ B : Finset ℕ, (∀ d ∈ B, d ∣ n.factorial) ∧ ∑ d ∈ B, d = m ∧ B.card ^ k < n) →
  ∀ ε : ℝ, 0 < ε → Filter.Eventually (fun n : ℕ => (Erdos18.practicalH n.factorial : ℝ) < (n : ℝ) ^ ε) Filter.atTop

/-- Open core: for every `k ≥ 1`, for all sufficiently large `n`, every integer `1 ≤ m ≤ n!` is a
sum of distinct divisors `B` of `n!` with `B.card ^ k < n`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, 1 ≤ m → m ≤ n.factorial →
    ∃ B : Finset ℕ, (∀ d ∈ B, d ∣ n.factorial) ∧ ∑ d ∈ B, d = m ∧ B.card ^ k < n

theorem main : H1 → H2 → type_of% @Erdos18.erdos_18b :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos18_erdos_18b_R1
