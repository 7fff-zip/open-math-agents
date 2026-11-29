import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.Perm

/-!
# A proposed generalization of Marcus's inequality

Malkoun takes two partitions of the matrix indices and sums over pairs of
permutations that preserve their respective blocks. For a Hermitian positive
semidefinite matrix each diagonal entry is real.

[MathOverflow question 480580](https://mathoverflow.net/questions/480580)

Credit: @caprest
-/

namespace OMA.S_mo_480580

open scoped BigOperators ComplexOrder

/-- The product of the symmetric groups of the equivalence classes of `r`. -/
noncomputable def blockPerms {n : ℕ} (r : Setoid (Fin n)) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun σ => ∀ i, r.r i (σ i)

theorem main : ∀ (n : ℕ) (r s : Setoid (Fin n)) (A : Matrix (Fin n) (Fin n) ℂ),
    A.PosSemidef →
    (((blockPerms r) ∩ (blockPerms s)).card : ℝ) * (∏ i, (A i i).re) ≤
      (∑ σ ∈ blockPerms r, ∑ τ ∈ blockPerms s, ∏ i, A (σ i) (τ i)).re := by
  sorry

end OMA.S_mo_480580
