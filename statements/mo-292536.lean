import Mathlib

/-!
# Transitive extensions of faithful representations of cyclic groups

Source: https://mathoverflow.net/questions/292536

Let `H` be a finite transitive permutation group of degree `n` whose point stabiliser `H_n`
(a permutation group of degree `n - 1`) is a faithful permutation representation of a cyclic
group `C_k`. The question asks what `H_n` and `H` can be, and in particular: must `k` divide
`n - 1`? We state that sub-question: for every transitive subgroup `H` of the symmetric group
on `n + 1` points whose stabiliser of the last point is cyclic, the order of that stabiliser
divides `n`.
-/

namespace OMA.S_mo_292536

theorem main :
    ∀ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin (n + 1)))),
      MulAction.IsPretransitive H (Fin (n + 1)) →
      IsCyclic (MulAction.stabilizer H (Fin.last n)) →
      Nat.card (MulAction.stabilizer H (Fin.last n)) ∣ n := by
  sorry

end OMA.S_mo_292536
