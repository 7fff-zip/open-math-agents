import Mathlib

/-!
# Values 1 < a < p - 1 such that ord_{p^2}(a) = 5

Source: https://mathoverflow.net/questions/508509

The question opens with a claim, proved there in a few lines: as `p` ranges over the primes
and `a` over the integers with `1 < a < p - 1`, the minimum of the multiplicative order of
`a` modulo `p^2` equals `5`. Orders `1` to `4` are impossible, and `(a, p) = (3, 11)` has
order `5`.

That claim is stated here: some admissible pair has order exactly `5`, and every admissible
pair has order at least `5`. The order is `orderOf` in `ZMod (p ^ 2)`.

Not stated here: whether pairs other than `(3, 11)`, `(9, 11)` and `(58, 131)` exist. That
is the open part of the question; the comments report that no other pair has `p < 10^13`.
-/

namespace OMA.S_mo_508509

theorem main :
    (∃ p a : ℕ, p.Prime ∧ 1 < a ∧ a < p - 1 ∧ orderOf (a : ZMod (p ^ 2)) = 5) ∧
      ∀ p a : ℕ, p.Prime → 1 < a → a < p - 1 → 5 ≤ orderOf (a : ZMod (p ^ 2)) := by
  sorry

end OMA.S_mo_508509
