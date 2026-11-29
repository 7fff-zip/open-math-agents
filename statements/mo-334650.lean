import Mathlib

/-!
# Factorizations of a positive rational as a product of distinct primes minus one

Source: https://mathoverflow.net/questions/334650
Credit: Sudharsan Rajendiran

Question Q2 of the post: for every positive rational `x`, are there finite sets `P` and `Q` of
odd primes, with `P ∪ Q` consisting of distinct primes (that is, `P` and `Q` are disjoint sets),
such that `∏_{p ∈ P} (p - 1) = x ∏_{q ∈ Q} (q - 1)`? We state the affirmative answer.

Conventions: `P` and `Q` are `Finset ℕ` (so each prime appears with multiplicity one), all their
elements are odd primes, `P` and `Q` are disjoint, and the products are taken in `ℚ`. As in the
post, `P` or `Q` may be empty (an empty product is `1`). The post also asks about congruence
conditions on the primes (Q3), which are not stated precisely there and are not included.
-/

namespace OMA.S_mo_334650

/-- Every positive rational `x` satisfies `∏_{p ∈ P} (p - 1) = x ∏_{q ∈ Q} (q - 1)` for some
disjoint finite sets `P`, `Q` of odd primes. -/
theorem main : ∀ x : ℚ, 0 < x → ∃ P Q : Finset ℕ, Disjoint P Q ∧
    (∀ p ∈ P ∪ Q, p.Prime ∧ p ≠ 2) ∧
    ∏ p ∈ P, ((p : ℚ) - 1) = x * ∏ q ∈ Q, ((q : ℚ) - 1) := by
  sorry

end OMA.S_mo_334650
