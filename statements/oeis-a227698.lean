import Mathlib

/-!
# OEIS A227698: Unbounded representation counts by two prime squares

Source: https://oeis.org/A227698

The order p ≤ q counts each representation once, including p = q.
The question whether arbitrarily large counts occur is stated directly.
-/

namespace OMA.S_oeis_a227698

noncomputable def representations (n : ℕ) : ℕ :=
  {pq : ℕ × ℕ | 3 < pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.1.Prime ∧ pq.2.Prime ∧
    pq.1 ^ 2 + pq.2 ^ 2 = 24 * n + 2}.ncard

theorem main :
    ∀ bound : ℕ, ∃ n : ℕ, bound ≤ representations n := by
  sorry

end OMA.S_oeis_a227698
