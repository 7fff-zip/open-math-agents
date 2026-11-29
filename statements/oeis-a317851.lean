import Mathlib

/-!
# OEIS A317851: primes p such that A090086(p+1) < p

Source: https://oeis.org/A317851
Credit: Sudharsan Rajendiran

A317851 lists the primes `p` such that `A090086(p+1) < p`, where `A090086(n)` is the smallest
pseudoprime to base `n`, not necessarily exceeding `n`: the least composite `k` with
`n^(k-1) ≡ 1 (mod k)`. Thomas Ordowski (Aug 2018) conjectured that the sequence contains all
sufficiently large primes (probably all primes except 2, 3, 5, ..., 461 and 571).

Conventions: composite means `1 < k ∧ ¬ k.Prime`; `A090086 n` is the `sInf` of the set of such
pseudoprimes (this set is nonempty for every base). The conjecture is stated as: there is `N` such
that every prime `p ≥ N` satisfies `A090086(p+1) < p`.
-/

namespace OMA.S_oeis_a317851

/-- A090086(n): the smallest composite `k` with `n^(k-1) ≡ 1 (mod k)`. -/
noncomputable def A090086 (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 < k ∧ ¬ k.Prime ∧ n ^ (k - 1) ≡ 1 [MOD k]}

theorem main : ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → A090086 (p + 1) < p := by
  sorry

end OMA.S_oeis_a317851
