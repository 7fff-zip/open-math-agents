import Mathlib

/-!
# Infinitely many self-prefix powers of 2 in base 10

Source: https://arxiv.org/html/2607.23662

A positive exponent is a hit when its decimal digits are an initial part
of the decimal digits of the corresponding power of 2. The inequalities
use the arithmetic criterion stated in the paper.
-/

namespace OMA.S_arxiv_2607_23662

theorem main :
    {m : ℕ | 0 < m ∧ ∃ k : ℕ,
      m * 10 ^ k ≤ 2 ^ m ∧ 2 ^ m < (m + 1) * 10 ^ k}.Infinite := by
  sorry

end OMA.S_arxiv_2607_23662
