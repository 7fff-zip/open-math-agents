import Mathlib

/-!
# Sperner property of the lattice of order ideals of the divisibility poset

Source: https://mathoverflow.net/questions/455518
Credit: Sudharsan Rajendiran

Let `P_n = {1, ..., n}` ordered by divisibility and `L_n` the distributive lattice of order ideals
of `P_n`. Question 1 asks whether `L_n` is Sperner; the asker reports that it is Sperner for
`n ≤ 15` (widths `1, 2, 2, 4, 4, 8, 10, 15, 21, 40, 45, 87` for `n ≥ 2`). We state the expected
positive answer: `L_n` is Sperner for every `n`.

Conventions: an order ideal of `P_n` is a set `D ⊆ {1, ..., n}` closed under taking divisors; `L_n`
is ordered by inclusion and graded by the cardinality of the ideal. Sperner means that every
antichain of `L_n` is no larger than some rank level `{D ∈ L_n : |D| = k}`.
-/

namespace OMA.S_mo_455518

/-- `D` is an order ideal of `({1, ..., n}, ∣)`. -/
def IsIdeal (n : ℕ) (D : Finset ℕ) : Prop :=
  D ⊆ Finset.Icc 1 n ∧ ∀ x ∈ D, ∀ d : ℕ, d ∣ x → d ∈ D

open Classical in
/-- The elements of `L_n`: all order ideals of `P_n`. -/
noncomputable def ideals (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter (IsIdeal n)

theorem main :
    ∀ n : ℕ, ∀ A : Finset (Finset ℕ), A ⊆ ideals n → IsAntichain (· ⊆ ·) (A : Set (Finset ℕ)) →
      ∃ k : ℕ, A.card ≤ ((ideals n).filter (fun D => D.card = k)).card := by
  sorry

end OMA.S_mo_455518
