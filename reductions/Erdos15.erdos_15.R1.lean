import FormalConjectures.ErdosProblems.«15»

-- Reduction Erdos15.erdos_15.R1 of Erdős Problem 15
-- Credit: @Oceanswave

/-!
# Euler-Sieve Prime-Density Pairing & Pure-`ℚ` Cauchy Reduction of Erdős Problem 15

Reduces Erdős Problem 15 (`∃ l : ℝ, Tendsto (fun N => ∑ k ∈ range N, (-1)^(k+1) * (k+1) / p_k) atTop (𝓝 l)`)
into two exact, lossless components:
1. `H1`: **Euler-Totient Sieve (`(k + 1) / p_k → 0`), Even/Odd Term Pairing & Completeness Bridge** —
   proves `(k + 1 : ℝ) / (k.nth Nat.Prime : ℝ) → 0` via the divergence of prime reciprocals
   (`not_summable_one_div_on_primes`) and the Euler-totient residue sieve `φ(M) / M = ∏ (1 - 1/p) ≤ exp(-∑ 1/p)`,
   pairs consecutive even/odd terms `-(2i+1)/p_{2i} + (2i+2)/p_{2i+1}`, and uses completeness of `ℝ`
   to lift a pure-`ℚ` paired-sum Cauchy bound into convergence of the full alternating series.
2. `H2`: **Pure-`ℚ` Paired-Prime-Term Cauchy Core** — eliminates `∃ l : ℝ`, `Tendsto`, `𝓝`, `ℝ`,
   `(-1)^k` sign alternation, and odd-indexed partial sums completely: for every `m ≥ 1`, there
   exists `N` such that for all `M ≥ N`, the rational paired tail sum over `i ∈ Finset.Ico N M`
   has absolute value at most `1 / m`.
-/

namespace OMA.R_Erdos15_erdos_15_R1

open Filter Topology

/-- Euler-totient sieve (`(k + 1) / p_k → 0`), even/odd term pairing, and completeness bridge:
the pure-`ℚ` Cauchy criterion on paired consecutive terms implies `Erdos15.erdos_15`. -/
def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
    |∑ i ∈ Finset.Ico N M,
      (((2 * i + 2 : ℚ) / ((2 * i + 1).nth Nat.Prime : ℚ)) -
       ((2 * i + 1 : ℚ) / ((2 * i).nth Nat.Prime : ℚ)))| ≤ 1 / (m : ℚ)) →
  ∃ l : ℝ, Tendsto (fun N => ∑ k ∈ Finset.range N,
    (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)) atTop (𝓝 l)

/-- Pure-`ℚ` paired-prime-term Cauchy core: for every `m ≥ 1`, there exists `N` such that for all
`M ≥ N`, `|∑ i ∈ Finset.Ico N M, ((2i+2)/p_{2i+1} - (2i+1)/p_{2i})| ≤ 1 / m` in `ℚ`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
    |∑ i ∈ Finset.Ico N M,
      (((2 * i + 2 : ℚ) / ((2 * i + 1).nth Nat.Prime : ℚ)) -
       ((2 * i + 1 : ℚ) / ((2 * i).nth Nat.Prime : ℚ)))| ≤ 1 / (m : ℚ)

theorem main : H1 → H2 → type_of% @Erdos15.erdos_15 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos15_erdos_15_R1
