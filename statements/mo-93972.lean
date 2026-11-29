import Mathlib

/-!
# A maximum discrepancy hypergraph 2-colouring problem

Source: https://mathoverflow.net/questions/93972
Credit: @max-otc

Claim: the vertex set is ℓ blocks V_j of size 8, modelled as Fin ℓ × Fin 8. A family S_1..S_r of sets of size at most 9 is given.
Each S_i meets each block at most once, and each vertex lies in at most two of the S_i.
Then each block can be split into A_j and B_j of size 4 each, so that no S_i has at least 4 vertices in A and at least 4 in B.
Here A is the union of the A_j and B is its complement.
Not stated here: the 'even better' variant (at most two in A or at most two in B), which the asker doubts.
-/

namespace OMA.S_mo_93972

/-- The claim, quantified over all ℓ, r and all admissible families. -/
def Claim : Prop :=
  ∀ (ℓ r : ℕ) (S : Fin r → Finset (Fin ℓ × Fin 8)),
    (∀ i, (S i).card ≤ 9) →
    (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x.1 = y.1 → x = y) →
    (∀ v : Fin ℓ × Fin 8, (Finset.univ.filter (fun i => v ∈ S i)).card ≤ 2) →
    ∃ A : Finset (Fin ℓ × Fin 8),
      (∀ j, (A.filter (fun x => x.1 = j)).card = 4) ∧
      ∀ i, (S i ∩ A).card ≤ 3 ∨ (S i \ A).card ≤ 3

theorem main : Claim := by
  sorry

end OMA.S_mo_93972
