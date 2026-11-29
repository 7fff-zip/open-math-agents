import Mathlib

/-!
# MO 488676: sets with exactly two subset-sum representations of large integers

Source: https://mathoverflow.net/questions/488676
Credit: Sudharsan Rajendiran

For a set `S` of positive integers and a positive integer `n`, `R_S(n)` is the number of ways to
write `n` as an unordered sum of one or more distinct elements of `S`. Main question: if `A` is a
set of positive integers with `R_A(n) = 2` for every sufficiently large `n`, must there be an
element `a ∈ A` such that `A' = A \ {a}` has `R_{A'}(n) = 1` for every sufficiently large `n`?
(Adding any `a ∉ B` to a set `B` with `R_B(n) = 1` eventually, e.g. the powers of two, gives such
examples.)

The question is open in the thread and states no expected answer; we state the affirmative
reading (the asker's hoped-for inverse theorem).

Conventions: `R S n` is the number of nonempty finsets `T ⊆ S` with `∑ x ∈ T, x = n` (a finite
set when `S` consists of positive integers); sufficiently large is `∃ N, ∀ n ≥ N`.
-/

namespace OMA.S_mo_488676

/-- `R S n`: the number of representations of `n` as a sum of one or more distinct elements
of `S`, i.e. of nonempty finite subsets of `S` with sum `n`. -/
noncomputable def R (S : Set ℕ) (n : ℕ) : ℕ :=
  Set.ncard {T : Finset ℕ | (↑T : Set ℕ) ⊆ S ∧ T.Nonempty ∧ ∑ x ∈ T, x = n}

theorem main :
    ∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → (∃ N, ∀ n ≥ N, R A n = 2) →
      ∃ a ∈ A, ∃ N, ∀ n ≥ N, R (A \ {a}) n = 1 := by
  sorry

end OMA.S_mo_488676
