import Mathlib

/-!
# Density of the set of unique sums

Source: https://mathoverflow.net/questions/240196
Credit: @jarrettbranch

Set `U_1 = {1, 2}` and `U_{n+1} = U_n ∪ A_n`, where `A_n` is the set of numbers not in `U_n` that
can be uniquely written as a sum of `2` elements of `U_n`, and `U = ⋃ U_n`. The question asks for
`liminf_{n→∞} |U ∩ {1, …, n}| / n`, and the asker conjectures *that the value I look for might be
zero*.

Conventions:
* "A sum of `2` elements" is read, as for Ulam numbers, as a sum `a + b` of two distinct elements
  `a < b` of `U_n`; uniquely means exactly one such pair. The new elements are `≤ 2 max U_n`.
* `step` maps `U_n` to `U_{n+1}`, and `U = ⋃_n step^[n] {1, 2}`.
* The ratios are in `[0, 1]`, so the liminf is `0` iff for every `ε > 0` the ratio is `< ε` for
  infinitely many `n`; `main` states this.
-/

namespace OMA.S_mo_240196

open Classical

/-- `U_{n+1}` from `U_n`. -/
def step (S : Finset ℕ) : Finset ℕ :=
  S ∪ (Finset.range (2 * S.sup id + 1)).filter fun m =>
    m ∉ S ∧ ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = m).card = 1

/-- The set `U`. -/
def U : Set ℕ := ⋃ n : ℕ, (step^[n] {1, 2} : Finset ℕ)

/-- The conjecture of mo-240196: the lower density of `U` is `0`. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n, N ≤ n ∧ 0 < n ∧
    ((((Finset.Icc 1 n).filter fun m => m ∈ U).card : ℝ) / n) < ε := by
  sorry

end OMA.S_mo_240196
