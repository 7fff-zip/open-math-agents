import Mathlib

/-!
# Replacing decimal digits by their k-th powers and rationality

Source: https://mathoverflow.net/questions/151131
Credit: Sudharsan Rajendiran

For `α = 0.a_1 a_2 a_3 ...` (decimal digits `a_i`) and `k >= 1`, let `β = 0.(a_1^k)(a_2^k)(a_3^k)...`
be the number whose decimal digits are the concatenation of the decimal representations of the
numbers `a_i^k` (for example, `k = 2` and `α = 0.12345` give `β = 0.1491625`). The asker proved that
for `k = 2` rationality of `β` does not imply rationality of `α`, and that it does for every odd
`k >= 3`, and asks whether for every even `k >= 4`: if `β` is rational then `α` is rational. We state
the affirmative answer.

Conventions: the digits are an arbitrary sequence `a : ℕ → ℕ` with `a i < 10` (index `i` is the
`(i+1)`-th decimal place), and `α = ∑ a_i / 10^(i+1)`; a digit sequence ending in all `9`s gives a
rational `α`, so no normalization of the expansion is needed. The block of `a_i` has
`len i = max 1 (number of decimal digits of a_i^k)` digits (the digit `0` gives the block `0`), and
with `L n = len 0 + ... + len (n-1)` the block `a_i^k` occupies decimal places `L i + 1, ..., L (i+1)`,
so `β = ∑ a_i^k / 10^(L (i+1))`. Rationality of a real `x` is `¬ Irrational x`.
-/

namespace OMA.S_mo_151131

/-- The number `0.a_1 a_2 a_3 ...` with digit `a i` in decimal place `i + 1`. -/
noncomputable def alpha (a : ℕ → ℕ) : ℝ :=
  ∑' i : ℕ, (a i : ℝ) / 10 ^ (i + 1)

/-- The number of decimal digits used to write `a_i^k` (at least one, for the digit `0`). -/
def len (k : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  max 1 (Nat.digits 10 (a i ^ k)).length

/-- The total length of the first `n` blocks. -/
def L (k : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, len k a i

/-- The number `0.(a_1^k)(a_2^k)(a_3^k)...` obtained by concatenating the decimal representations. -/
noncomputable def beta (k : ℕ) (a : ℕ → ℕ) : ℝ :=
  ∑' i : ℕ, ((a i ^ k : ℕ) : ℝ) / 10 ^ (L k a (i + 1))

theorem main :
    ∀ k : ℕ, 4 ≤ k → Even k → ∀ a : ℕ → ℕ, (∀ i, a i < 10) →
      ¬ Irrational (beta k a) → ¬ Irrational (alpha a) := by
  sorry

end OMA.S_mo_151131
