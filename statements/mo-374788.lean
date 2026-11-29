import Mathlib

/-!
# MathOverflow 374788: generalized Ordowski conjecture for OEIS A002326

Source: https://mathoverflow.net/questions/374788
Credit: Sudharsan Rajendiran

A002326(n) is the least `m ≥ 1` with `(2n + 1) ∣ 2^m - 1` (the multiplicative order of `2` modulo
`2n + 1`). Thomas Ordowski conjectured that `a((p^3 - 1)/2) = p · a((p^2 - 1)/2)` for every odd prime
`p`; the question (2020) proposes the generalization `a((p^(k+1) - 1)/2) = p · a((p^k - 1)/2)` for
every odd prime `p` and every integer `k ≥ 2` (no counterexample with `p, k ≤ 1000`). We state the
generalized conjecture (which contains Ordowski's as `k = 2`).

Conventions: `a n` is `sInf {m | 1 ≤ m ∧ (2n + 1) ∣ 2^m - 1}` over `ℕ` (the set is nonempty since
`2n + 1` is odd); `(p^k - 1)/2` is natural-number division, exact for odd `p`.
-/

namespace OMA.S_mo_374788

/-- A002326(n): the least `m ≥ 1` with `(2n + 1) ∣ 2^m - 1`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ (2 * n + 1) ∣ 2 ^ m - 1}

theorem main :
    ∀ p k : ℕ, p.Prime → p ≠ 2 → 2 ≤ k →
      a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2) := by
  sorry

end OMA.S_mo_374788
