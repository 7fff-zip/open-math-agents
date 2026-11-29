import Mathlib

/-!
# Consecutive primes mod 3 do not eventually alternate

Source: https://mathoverflow.net/questions/154739
Credit: @jarrettbranch

Consider the binary sequence of the primes `> 3` modulo `3` (each is `≡ 1` or `≡ 2`). The question
asks, besides Dirichlet's theorem: *can you prove that it does not eventually cycle forever with a
simple "12" repetition?*

Conventions:
* `p n = Nat.nth Nat.Prime n` is the `n`-th prime (`p 0 = 2`). Eventually cycling with "12" means
  that from some index on, consecutive primes have different residues mod `3`.
* `main` states that this does not happen.
-/

namespace OMA.S_mo_154739

/-- The sequence of primes mod 3 does not eventually alternate. -/
theorem main : ¬ ∃ N : ℕ, ∀ n, N ≤ n →
    Nat.nth Nat.Prime (n + 1) % 3 ≠ Nat.nth Nat.Prime n % 3 := by
  sorry

end OMA.S_mo_154739
