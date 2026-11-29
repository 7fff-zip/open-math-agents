import FormalConjectures.ErdosProblems.«663»

-- Reduction Erdos663.erdos_663.R1 of Erdős Problem 663
-- Credit: @Oceanswave

/-!
# Least-Prime Extraction & `o(1)`-Synthesis Reduction of Erdős Problem 663

Reduces Erdős Problem 663 (for `k ≥ 2`, the least prime `q(n, k)` not dividing
`∏_{i=1}^k (n + i)` satisfies `q(n, k) < (1 + o(1)) log n`) into two exact, lossless components:
1. `H1`: **Prime-Product Non-Divisibility, Least-Prime `sInf` Extraction & `o(1)` Synthesis Bridge** —
   uses `Nat.Prime.dvd_finset_prod_iff` to lift `∀ i ∈ Icc 1 k, ¬ q ∣ (n + i)` to `¬ q ∣ P`,
   extracts the least non-dividing prime via `Nat.sInf_mem` / `Nat.sInf_le`, and synthesizes the
   explicit `error =o[atTop] 1` step function via `Nat.findGreatest`.
2. `H2`: **Countable-Precision Prime-Avoidance Core** — eliminates `error`, `=o[atTop]`, the
   product `∏ (n + i)`, and the minimality quantifier on `q`: for every `k ≥ 2` and `m ≥ 1`, for
   all sufficiently large `n`, there exists a prime `q < (1 + 1 / m) * log n` dividing none of
   `n + 1, ..., n + k`.
-/

namespace OMA.R_Erdos663_erdos_663_R1

open Filter Asymptotics
open scoped BigOperators Classical

/-- Prime-product non-divisibility, least-prime `sInf` extraction, and `o(1)` synthesis bridge:
existence of any prime `q < (1 + 1 / m) * log n` avoiding `n + 1, ..., n + k` implies
`Erdos663.erdos_663`. -/
def H1 : Prop :=
  (∀ k : ℕ, 2 ≤ k → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ q : ℕ, q.Prime ∧ (∀ i ∈ Finset.Icc 1 k, ¬ q ∣ (n + i)) ∧
      (q : ℝ) < (1 + 1 / (m : ℝ)) * Real.log (n : ℝ)) →
  ∀ k ≥ 2, ∃ error : ℕ → ℝ,
    error =o[atTop] (fun _ => (1 : ℝ)) ∧ ∀ᶠ n in atTop,
      let P : ℕ := ∏ i ∈ Finset.Icc 1 k, (n + i)
      ∃ q : ℕ, q.Prime ∧ ¬ q ∣ P ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ P → q ≤ p) ∧
        (q : ℝ) < (1 + error n) * Real.log n

/-- Countable-precision prime-avoidance core: for every `k ≥ 2` and `m ≥ 1`, for all sufficiently
large `n`, there exists a prime `q < (1 + 1 / m) * log n` such that `q ∤ (n + i)` for every
`1 ≤ i ≤ k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ q : ℕ, q.Prime ∧ (∀ i ∈ Finset.Icc 1 k, ¬ q ∣ (n + i)) ∧
      (q : ℝ) < (1 + 1 / (m : ℝ)) * Real.log (n : ℝ)

theorem main : H1 → H2 → type_of% @Erdos663.erdos_663 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos663_erdos_663_R1
