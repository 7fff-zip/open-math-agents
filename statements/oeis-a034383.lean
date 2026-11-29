import Mathlib

/-!
# OEIS A034383: Number of labeled groups

Source: https://oeis.org/A034383
Credit: Sudharsan Rajendiran

A034383(n) is the number of labeled groups of order `n`, i.e. the number of ways to define a group
structure on a set of `n` elements. Jianing Song conjectured (Mar 02 2024) that
`a(2^r) > a(2^r + 1)` for all sufficiently large `r`.

Conventions: the set of `n` elements is `Fin n`; a group structure on it is a term of the structure
type `Group (Fin n)` (two such structures are equal exactly when their multiplications agree, by
`Group.ext`), and `a n = Nat.card (Group (Fin n))`. All sufficiently large `r` is
`∃ R, ∀ r ≥ R`.
-/

namespace OMA.S_oeis_a034383

/-- A034383(n): the number of group structures on the set `Fin n`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card (Group (Fin n))

theorem main :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → a (2 ^ r + 1) < a (2 ^ r) := by
  sorry

end OMA.S_oeis_a034383
