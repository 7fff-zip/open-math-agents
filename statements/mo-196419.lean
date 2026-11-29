import Mathlib

/-! Source: https://mathoverflow.net/questions/196419 -/

namespace OMA.S_mo_196419

abbrev Bag (n : ℕ) := Finset (Fin n)
abbrev Table (n k : ℕ) := Bag n → Fin (k+1)

/-- Multiplicities describe a multiset, including bags repeated inside each other. -/
def valid {n k : ℕ} (m : Table n k) : Prop :=
  (∑ S, (m S).val) = k ∧
  (∀ S, 0 < (m S).val → Odd S.card) ∧
  (∀ S T, 0 < (m S).val → 0 < (m T).val → Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) ∧
  ∀ i : Fin n, ∃ S, i ∈ S ∧ 0 < (m S).val

def relabel {n k : ℕ} (π : Equiv.Perm (Fin n)) (m : Table n k) : Table n k :=
  fun S => m (S.map π.symm.toEmbedding)

abbrev Config (n k : ℕ) := {m : Table n k // valid m}

/-- Isomorphism means that one permutation of the marbles relabels all the bags. -/
def isoRel {n k : ℕ} (x y : Config n k) := ∃ π : Equiv.Perm (Fin n), relabel π y.val = x.val

noncomputable def typeCount (n k : ℕ) := Nat.card (Quot (@isoRel n k))

open Classical in
noncomputable def fixedCount {n : ℕ} (k : ℕ) (π : Equiv.Perm (Fin n)) :=
  (Finset.univ.filter (fun m : Table n k => valid m ∧ ∀ S, m (S.map π.symm.toEmbedding) = m S)).card

theorem main : ∀ n k : ℕ, typeCount n k =
    (∑ π : Equiv.Perm (Fin n), fixedCount k π) / n.factorial := by sorry

end OMA.S_mo_196419
