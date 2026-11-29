import Mathlib

/-!
# Two primes between consecutive squares

Source: arXiv:2511.05603
Credit: @jarrettbranch

The paper comments on Spencer-Brown's claimed proofs of *the conjecture that there are at least two
prime numbers between any consecutive squared numbers* (a strengthening of Legendre's conjecture).

Conventions:
* For every `n ≥ 1` there are at least two primes `p` with `n^2 < p < (n+1)^2`.
* `main` states the conjecture.
-/

namespace OMA.S_arxiv_2511_05603

/-- At least two primes lie strictly between `n^2` and `(n+1)^2`, for every `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 0 < n →
    2 ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card := by
  sorry

end OMA.S_arxiv_2511_05603
