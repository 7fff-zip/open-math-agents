import Mathlib

/-!
# A sum of reciprocals of squarefree integers with `2k` prime factors

Source: https://mathoverflow.net/questions/456377
Credit: @jarrettbranch

Fix positive integers `k` and `n`, let `N_1, …, N_r` be the squarefree integers `≤ n` with exactly
`2k` distinct prime factors and `S = Σ_j 1/N_j`. For each `j` choose a factorization `N_j = P_j Q_j`
into two numbers with exactly `k` prime factors each and `Q_j > P_j`. The asker conjectures *that
there exists a choice of factorizations such that `S ≤ (1/√n) Σ_j 1/P_j`*.

Conventions:
* A choice of factorizations is a function `P` on these `N`, with `P N ∣ N`, `P N` having exactly
  `k` prime factors and `P N < N / P N`; then `Q = N / P N` has the other `k` prime factors.
* `main` states the conjecture.
-/

namespace OMA.S_mo_456377

/-- The squarefree integers `≤ n` with exactly `2k` prime factors. -/
def A (k n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun N => Squarefree N ∧ N.primeFactors.card = 2 * k

/-- The conjecture of mo-456377. -/
theorem main : ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → ∃ P : ℕ → ℕ,
    (∀ N ∈ A k n, P N ∣ N ∧ (P N).primeFactors.card = k ∧ P N < N / P N) ∧
    ∑ N ∈ A k n, (1 : ℝ) / N ≤ 1 / Real.sqrt n * ∑ N ∈ A k n, (1 : ℝ) / P N := by
  sorry

end OMA.S_mo_456377
