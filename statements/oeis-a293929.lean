import Mathlib

/-!
# OEIS A293929: smallest number that cannot be collapsed to a single digit with fewer than n plus signs

Source: https://oeis.org/A293929
Credit: Sudharsan Rajendiran

A293929(n) is the smallest number in base 10 that cannot be collapsed to a single digit using
fewer than `n` plus signs. Collapsing means repeatedly inserting one or more plus signs between
the decimal digits of the current number and performing the addition, until a single digit
remains; the cost is the total number of plus signs inserted. For example `118 -> 1+18 = 19 ->
1+9 = 10 -> 1+0 = 1` uses three plus signs.

Two conjectures from the entry are stated (as a conjunction):
* Simon Demers and J. Stauduhar (Nov 2017): every term `a(n) > 0` has digital root `1`, i.e.
  `a(n) % 9 = 1` for `n ≥ 1`.
* Simon Demers (Nov 2017): `a(n) ≤ (a(n-1) - 1)^2 / 3 + a(n-2)` for `n > 1` (stated over `ℚ`).

Conventions: a single application on `x` with `k ≥ 1` plus signs splits the big-endian decimal
digit list of `x` into `k + 1` nonempty contiguous blocks and adds their values (blocks may have
leading zeros, e.g. `1+0`). A collapse of `x` is a finite chain `z 0 = x, ..., z r < 10` of
applications; it uses the sum of their plus-sign counts. `a n` is the least `x` that has no
collapse using `m` plus signs for any `m < n` (so `a 0 = 0`). The sequence is believed to be
infinite; since `sInf` of an empty set is `0`, each claim is stated for those `n` for which some
number needs at least `n` plus signs. The definitions reproduce the data `0, 10, 19, 118, 3187`
(and `3014173` needs `5` plus signs), checked numerically.
-/

namespace OMA.S_oeis_a293929

/-- `Step x y k`: inserting `k ≥ 1` plus signs between the decimal digits of `x` and adding gives
`y`. The big-endian digit list of `x` is split into `k + 1` nonempty contiguous blocks. -/
def Step (x y k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ blocks : List (List ℕ), blocks.flatten = (Nat.digits 10 x).reverse ∧
    (∀ b ∈ blocks, b ≠ []) ∧ blocks.length = k + 1 ∧
    y = (blocks.map fun b => Nat.ofDigits 10 b.reverse).sum

/-- `x` can be collapsed to a single digit using at most `m` plus signs in total. -/
def CollapsesWith (x m : ℕ) : Prop :=
  ∃ (r : ℕ) (z k : ℕ → ℕ), z 0 = x ∧ z r < 10 ∧ (∀ i < r, Step (z i) (z (i + 1)) (k i)) ∧
    ∑ i ∈ Finset.range r, k i ≤ m

/-- A293929(n): the smallest number that cannot be collapsed to a single digit using fewer than
`n` plus signs. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {x : ℕ | ∀ m < n, ¬ CollapsesWith x m}

theorem main :
    (∀ n : ℕ, 1 ≤ n → (∃ x : ℕ, ∀ m < n, ¬ CollapsesWith x m) → a n % 9 = 1) ∧
    (∀ n : ℕ, 2 ≤ n → (∃ x : ℕ, ∀ m < n, ¬ CollapsesWith x m) →
      (a n : ℚ) ≤ ((a (n - 1) : ℚ) - 1) ^ 2 / 3 + (a (n - 2) : ℚ)) := by
  sorry

end OMA.S_oeis_a293929
