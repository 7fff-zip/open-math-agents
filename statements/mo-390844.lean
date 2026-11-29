import Mathlib

/-!
# Full column rank of a Hadamard product

Source: https://mathoverflow.net/questions/390844

Question (MathOverflow 390844). For complex `d × p` matrices `D` and `E`, with `D` of full
column rank, under what condition on `E` is the Hadamard (entrywise) product `D ⊙ E` also of
full column rank?

An answer on the thread gives the condition on `E` alone: there is a full column rank `D` with
`D ⊙ E` of full column rank if and only if `E` contains a nonzero transversal, that is, `p`
nonzero entries of `E` in pairwise distinct rows, one in each column.

`main` states this characterization. Full column rank of a `d × p` matrix means rank `p`, and a
nonzero transversal is an injective choice of rows `f : Fin p → Fin d` with `E (f j) j ≠ 0` for
every column `j`.
-/

namespace OMA.S_mo_390844

open Matrix

/-- For every complex `d × p` matrix `E`, there is a matrix `D` of rank `p` whose Hadamard product
with `E` also has rank `p` if and only if `E` has a nonzero transversal: an injective
`f : Fin p → Fin d` with `E (f j) j ≠ 0` for all `j`. -/
theorem main :
    ∀ (d p : ℕ) (E : Matrix (Fin d) (Fin p) ℂ),
      (∃ D : Matrix (Fin d) (Fin p) ℂ, D.rank = p ∧ (D ⊙ E).rank = p) ↔
        ∃ f : Fin p → Fin d, Function.Injective f ∧ ∀ j, E (f j) j ≠ 0 := by
  sorry

end OMA.S_mo_390844
