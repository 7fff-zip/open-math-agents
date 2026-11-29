import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# When a bipartite incidence matrix has full row rank

Source: https://mathoverflow.net/questions/264569.

A set of selected columns is indexed by the left vertices. Its perfect matchings
are permutations of the rows, and the signed matching sum depends on the
chosen ordering only up to sign. The criterion works over every field, with
the integer signed sum mapped to that field.
-/

namespace OMA.S_mo_264569

noncomputable def biadjacency (K L R : Type) [Field K] (E : L → R → Prop) : Matrix L R K := by
  classical
  exact fun i j => if E i j then 1 else 0

def IsMatching {L R : Type} (E : L → R → Prop) (j : L ↪ R) (σ : Equiv.Perm L) : Prop :=
  ∀ i, E (σ i) (j i)

noncomputable def signedMatchingSum {L R : Type} [Fintype L] [DecidableEq L]
    (E : L → R → Prop) (j : L ↪ R) : ℤ := by
  classical
  exact ∑ σ : Equiv.Perm L, if IsMatching E j σ then (Equiv.Perm.sign σ : ℤ) else 0

theorem main :
    ∀ (K L R : Type) [Field K] [Fintype L] [DecidableEq L] [Fintype R] (E : L → R → Prop),
      ((biadjacency K L R E).rank = Fintype.card L ↔
        ∃ j : L ↪ R, (signedMatchingSum E j : K) ≠ 0) ∧
      (∀ (j : L ↪ R) (σ : Equiv.Perm L),
        IsMatching E j σ → (∀ τ, IsMatching E j τ → τ = σ) →
        (biadjacency K L R E).rank = Fintype.card L) := by
  sorry

end OMA.S_mo_264569

