import Mathlib

/-!
# Primes of the form (q^n - 1)/(q - 1)

Source: arXiv:2106.00346
Credit: @jarrettbranch

The natural degree of `PSL_n(q)` is `(q^n - 1)/(q - 1)`. Based on the Bateman–Horn conjecture the
paper supports *a conjecture that for each prime n ≥ 3 there are infinitely many primes of this
form, even if one restricts to prime values of q.*

Conventions:
* `(q^n - 1)/(q - 1) = 1 + q + ⋯ + q^{n-1}`.
* `main` states the stronger form: for each prime `n ≥ 3`, there are infinitely many primes `q` with
  `1 + q + ⋯ + q^{n-1}` prime.
-/

namespace OMA.S_arxiv_2106_00346

/-- The conjecture of arXiv:2106.00346 (prime `q` version). -/
theorem main : ∀ n : ℕ, n.Prime → 3 ≤ n →
    {q : ℕ | q.Prime ∧ (∑ i ∈ Finset.range n, q ^ i).Prime}.Infinite := by
  sorry

end OMA.S_arxiv_2106_00346
