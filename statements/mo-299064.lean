import Mathlib

/-!
# Decomposing a finite subset of ℤ into a sumset of irreducibles

Source: https://mathoverflow.net/questions/299064
Credit: Sudharsan Rajendiran

A set `A ⊆ ℤ` is irreducible if `|A| ≥ 2` and there are no `X, Y ⊆ ℤ` with `|X|, |Y| ≥ 2` and
`A = X + Y`. For `X ⊆ ℤ`, `L(X)` is the set of `k ≥ 1` such that `X = A_1 + ... + A_k` with all `A_i`
irreducible. The question asks whether there is a finite `X ⊆ ℤ` with `|L(X)| ≥ 2` and `2 ∉ L(X)`.
No answer is conjectured, but a brute-force search finds no such `X` inside any interval of width at
most 17; we state the corresponding negative answer: every finite `X` with `|L(X)| ≥ 2` has
`2 ∈ L(X)`.

Conventions: sets are `Finset ℤ` with pointwise addition. This loses nothing: a summand of a finite
sumset of nonempty sets is finite, so all sets occurring in decompositions of a finite set are finite.
`|L(X)| ≥ 2` is written as the existence of two distinct elements of `L(X)`.
-/

namespace OMA.S_mo_299064

open Pointwise

/-- `A` is irreducible: `|A| ≥ 2` and `A` is not `X + Y` with `|X|, |Y| ≥ 2`. -/
def Irred (A : Finset ℤ) : Prop :=
  2 ≤ A.card ∧ ¬ ∃ X Y : Finset ℤ, 2 ≤ X.card ∧ 2 ≤ Y.card ∧ A = X + Y

/-- `k ∈ L(X)`: `X` is a sum of `k ≥ 1` irreducible sets. -/
def InL (X : Finset ℤ) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ A : Fin k → Finset ℤ, (∀ i, Irred (A i)) ∧ ∑ i, A i = X

theorem main :
    ∀ X : Finset ℤ, (∃ j k : ℕ, j ≠ k ∧ InL X j ∧ InL X k) → InL X 2 := by
  sorry

end OMA.S_mo_299064
