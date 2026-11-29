import Mathlib

/-!
# OEIS A146304: Maximal non-attacking bishop placements on an n X n board

Source: https://oeis.org/A146304
Credit: Sudharsan Rajendiran

A146304(n) is the number of ways to place non-attacking bishops on an `n × n` chessboard such that
no further bishop can be added, i.e. the number of maximal independent vertex sets of the
`n × n` bishop graph. It is conjectured that `a(n) = O(n^(n-1))`; we state this with
`Asymptotics.IsBigO` along `Filter.atTop`.

Conventions: squares are `Fin n × Fin n`; two distinct squares attack each other iff they share a
diagonal (`i + j` equal) or an antidiagonal (`i - j` equal, computed in `ℤ`).
-/

namespace OMA.S_oeis_a146304

/-- Two distinct squares of the `n × n` board are on a common diagonal. -/
def attacks (n : ℕ) (x y : Fin n × Fin n) : Prop :=
  x ≠ y ∧ (((x.1 : ℕ) : ℤ) + (x.2 : ℕ) = ((y.1 : ℕ) : ℤ) + (y.2 : ℕ) ∨
    ((x.1 : ℕ) : ℤ) - (x.2 : ℕ) = ((y.1 : ℕ) : ℤ) - (y.2 : ℕ))

/-- A146304(n): the number of maximal sets of pairwise non-attacking bishops. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun S : Finset (Fin n × Fin n) =>
    (∀ x ∈ S, ∀ y ∈ S, ¬ attacks n x y) ∧ ∀ c, c ∉ S → ∃ s ∈ S, attacks n c s)).card

theorem main :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (n : ℝ) ^ (n - 1)) := by
  sorry

end OMA.S_oeis_a146304
