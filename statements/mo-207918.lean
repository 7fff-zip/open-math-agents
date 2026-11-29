import Mathlib

/-!
# Iterated product set inequalities in cancellative semigroups

Source: https://mathoverflow.net/questions/207918
Credit: Sudharsan Rajendiran

For a finite nonempty subset `A` of a group, Ruzsa proved `|A^n| ≤ (|AAA|/|A|)^{2n} |A|` for every
`n`, where `A^n` is the set of all products of `n` elements of `A` (and Plünnecke proved
`|A^n| ≤ (|AA|/|A|)^n |A|` in abelian groups). The question asks whether a similar statement holds in
cancellative semigroups: do there exist integers `k, c` such that for every finite nonempty subset
`A` of any cancellative semigroup and every `n`, `|A^n| ≤ (|A^k|/|A|)^{cn} |A|`? (A counterexample is
given in the question for non-cancellative semigroups.)

Conventions: semigroups are `S : Type` with `[Semigroup S] [IsCancelMul S]` (left and right
cancellative). `A^n` (for `n ≥ 1`) is `prodSet A (n - 1)`, defined by `prodSet A 0 = A` and
`prodSet A (m + 1) = prodSet A m * A` (pointwise product). Sizes are `Set.ncard`. The inequality is
multiplied out as `|A^n| * |A|^(c n) ≤ |A^k|^(c n) * |A|` in `ℕ`. We take `k ≥ 1` and `n ≥ 1`
(so that `A^k` and `A^n` are products of at least one element); `c` is a natural number (a negative
`c` cannot work, as `|A^k| ≥ |A|` by cancellativity).
-/

namespace OMA.S_mo_207918

open Pointwise

/-- `prodSet A m` is `A^(m+1)`, the set of all products of `m + 1` elements of `A`. -/
def prodSet {S : Type*} [Semigroup S] (A : Set S) : ℕ → Set S
  | 0 => A
  | m + 1 => prodSet A m * A

theorem main :
    ∃ k c : ℕ, 1 ≤ k ∧ ∀ (S : Type) [Semigroup S] [IsCancelMul S] (A : Set S),
      A.Finite → A.Nonempty → ∀ n : ℕ, 1 ≤ n →
        (prodSet A (n - 1)).ncard * A.ncard ^ (c * n) ≤
          (prodSet A (k - 1)).ncard ^ (c * n) * A.ncard := by
  sorry

end OMA.S_mo_207918
