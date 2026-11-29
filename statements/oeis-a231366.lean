import Mathlib

/-!
# OEIS A231366: Multiplicity of the sum of nondivisors

Sources: https://oeis.org/A231366 and https://oeis.org/A225775

The first claim bounds every fibre and asserts that two is attained.
The second identifies the values attained twice with the values attained
at consecutive positive integers.
-/

namespace OMA.S_oeis_a231366

def antisigma (n : ℕ) : ℕ := n * (n + 1) / 2 - ArithmeticFunction.sigma 1 n

noncomputable def multiplicity (k : ℕ) : ℕ∞ :=
  {n : ℕ | 0 < n ∧ antisigma n = k}.encard

theorem main :
    IsGreatest (Set.range multiplicity) 2 ∧
      ∀ k : ℕ, multiplicity k = 2 ↔
        ∃ n : ℕ, 0 < n ∧ antisigma n = k ∧ antisigma (n + 1) = k := by
  sorry

end OMA.S_oeis_a231366
