import FormalConjectures.ErdosProblems.«233»

-- Reduction Erdos233.erdos_233.R1 of Erdős Problem 233
-- Credit: @Oceanswave

/-!
# Dyadic-Block Second-Moment Reduction of Erdős Problem 233 (Heath-Brown Prime Gaps)

Reduces Erdős Problem 233 (`∑_{n < N} (primeGap n)^2 = O(N (log N)^2)`) into two exact, lossless
components:
1. `H1`: **Dyadic-Block Summation Bound** — a uniform bound `C * 2^k * k^2` on every dyadic block
   `∑_{n ∈ [2^k, 2^(k+1))} (primeGap n)^2` implies `∑_{n < N} (primeGap n)^2 = O(N (log N)^2)`.
2. `H2`: **Dyadic-Block Prime-Gap Second Moment** — existence of `C > 0` bounding every dyadic
   block `Ico (2^k) (2^(k+1))` by `C * 2^k * k^2`.
-/

namespace OMA.R_Erdos233_erdos_233_R1

open Filter Asymptotics
open scoped Classical

/-- Dyadic-block summation bound: a uniform bound `C * 2^k * k^2` on the sum of squared prime
gaps over each dyadic interval `[2^k, 2^(k+1))` (`k ≥ 1`) implies the global asymptotic bound
`∑_{n < N} (primeGap n)^2 = O(N * (log N)^2)`. -/
def H1 : Prop :=
  ∀ C : ℝ, 0 < C →
    (∀ k : ℕ, 1 ≤ k →
      ((∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (primeGap n) ^ 2 : ℕ) : ℝ) ≤
        C * (2 ^ k : ℝ) * (k : ℝ) ^ 2) →
    (fun N : ℕ => ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) * (Real.log (N : ℝ)) ^ 2)

/-- Dyadic-block second moment of prime gaps: there exists `C > 0` such that for every `k ≥ 1`,
`∑_{n ∈ [2^k, 2^(k+1))} (primeGap n)^2 ≤ C * 2^k * k^2`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    ((∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (primeGap n) ^ 2 : ℕ) : ℝ) ≤
      C * (2 ^ k : ℝ) * (k : ℝ) ^ 2

theorem main : H1 → H2 → type_of% @Erdos233.erdos_233 := by
  intro h1 ⟨C, hC, hblk⟩
  simpa [Nat.cast_sum, Nat.cast_pow] using h1 C hC hblk

end OMA.R_Erdos233_erdos_233_R1
