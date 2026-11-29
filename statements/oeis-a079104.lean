import Mathlib

/-!
# OEIS A079104: permutations with the minimum number of monotone 4-subsequences

Source: https://oeis.org/A079104
Credit: Sudharsan Rajendiran

A079104(n) (offset 1) is the number of permutations of length `n` containing the minimum number of
monotone subsequences of length 4. A079105(n) is the number of permutations of length `n` in which
all monotone subsequences of length 4 are descending or all such subsequences are ascending,
containing the minimum number of such subsequences subject to that constraint. Joseph Myers
conjectured that A079104 equals A079105 (and so has period 3) from `a(17)` onwards. We state
`A079104(n) = A079105(n)` for all `n ≥ 17`, with both sequences defined inline.

Conventions: a permutation of length `n` is `σ : Equiv.Perm (Fin n)`; a monotone subsequence of
length 4 is a 4-element set `S` of positions on which `σ` is strictly increasing (ascending) or
strictly decreasing (descending). Minimality is taken over all permutations of length `n`
(respectively over those satisfying the constraint).
-/

namespace OMA.S_oeis_a079104

/-- The number of ascending subsequences of length 4 of `σ`. -/
def inc4 {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.powersetCard 4 (Finset.univ : Finset (Fin n))).filter fun S =>
    ∀ i ∈ S, ∀ j ∈ S, i < j → σ i < σ j).card

/-- The number of descending subsequences of length 4 of `σ`. -/
def dec4 {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.powersetCard 4 (Finset.univ : Finset (Fin n))).filter fun S =>
    ∀ i ∈ S, ∀ j ∈ S, i < j → σ j < σ i).card

/-- The number of monotone subsequences of length 4 of `σ`. -/
def mono4 {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := inc4 σ + dec4 σ

/-- A079104(n): permutations of length `n` with the minimum number of monotone
4-subsequences. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ τ : Equiv.Perm (Fin n), mono4 σ ≤ mono4 τ).card

/-- The constraint of A079105: all monotone 4-subsequences are descending, or all are
ascending. -/
abbrev Constr {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop := inc4 σ = 0 ∨ dec4 σ = 0

/-- A079105(n): permutations satisfying the constraint with the minimum number of monotone
4-subsequences among those satisfying the constraint. -/
def b (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
    Constr σ ∧ ∀ τ : Equiv.Perm (Fin n), Constr τ → mono4 σ ≤ mono4 τ).card

theorem main : ∀ n : ℕ, 17 ≤ n → a n = b n := by
  sorry

end OMA.S_oeis_a079104
