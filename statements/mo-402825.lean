import Mathlib

/-!
# `(a - 1)^n n!` divides `a^(n-1) ∏_{i=1}^n (a^i - 1)`

Source: https://mathoverflow.net/questions/402825

Status: known result (olympiad-level problem quoted by Darij Grinberg on MathOverflow,
2021-08-30). The question asks for an explanation of this divisibility by a free action of the
symmetric group `S_n`; it states the divisibility itself as a problem with a known proof by
comparing `p`-adic valuations. This entry states the divisibility.

For every integer `a` and every positive integer `n`,
`(a - 1)^n · n! ∣ a^(n-1) · ∏_{i=1}^{n} (a^i - 1)`.
-/

namespace OMA.S_mo_402825

theorem main : ∀ (a : ℤ) (n : ℕ), 1 ≤ n →
    (a - 1) ^ n * (n.factorial : ℤ) ∣ a ^ (n - 1) * ∏ i ∈ Finset.Icc 1 n, (a ^ i - 1) := by
  sorry

end OMA.S_mo_402825
