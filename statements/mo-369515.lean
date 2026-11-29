import Mathlib

/-!
# The characteristic polynomial of C_n + C_n^T for the Boolean algebra has n + 1 irreducible factors

Source: https://mathoverflow.net/questions/369515
Credit: Sudharsan Rajendiran

Let `B_n` be the Boolean algebra of subsets of an `n`-element set (`n ≥ 2`) and `C_n` the matrix
indexed by `B_n` with entries `c_{i,j} = 1` if `i ≤ j` and `0` otherwise. Let `M_n = C_n + C_n^T`
and `f_n` its characteristic polynomial. The question asks whether `f_n` factors over `ℚ` into
exactly `n + 1` different irreducible factors (verified by the asker for `n ≤ 14`; e.g. for
`n = 6` the seven factors are `x - 2, x + 1, x - 1, x^2 + 7x + 2, x^2 - 11x + 2, x^2 - 5x + 2` and
`x^4 - 20x^3 - 161x^2 - 40x + 4`).

Conventions: `B_n` is `Finset (Fin n)` ordered by inclusion; matrices have entries in `ℚ`. The
distinct irreducible factors of `f_n` are the elements of the finset of normalized (monic)
irreducible factors `(normalizedFactors f_n).toFinset`, so the claim is that this finset has
`n + 1` elements.
-/

namespace OMA.S_mo_369515

/-- `C_n`: the zeta matrix of the Boolean algebra `B_n`, `c_{i,j} = 1` iff `i ⊆ j`. -/
def C (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℚ :=
  fun i j => if i ⊆ j then 1 else 0

/-- `M_n = C_n + C_n^T`. -/
def M (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℚ :=
  C n + (C n).transpose

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      (UniqueFactorizationMonoid.normalizedFactors (M n).charpoly).toFinset.card = n + 1 := by
  sorry

end OMA.S_mo_369515
