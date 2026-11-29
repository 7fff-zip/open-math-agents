import Mathlib

/-! An exact algorithm for adding the fewest arcs: enumerate cyclic vertex
orders, minimize the number of missing consecutive arcs, and return those
arcs. The graph may in particular be acyclic. -/
namespace OMA.S_mo_458401

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def tour {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) : Edges n :=
  Finset.univ.image fun i => (p i, p (i + 1))

def orders (n : ℕ) := permsOfList (List.finRange n)

def bestOrder {n : ℕ} [NeZero n] (G : Edges n) : Equiv.Perm (Fin n) :=
  ((orders n).argmin fun p => (tour p \ G).card).getD 1

def augmentation {n : ℕ} [NeZero n] (G : Edges n) : Edges n :=
  tour (bestOrder G) \ G

theorem main : ∀ (n : ℕ) [NeZero n] (G : Edges n),
    (orders n).length = n.factorial ∧ Disjoint G (augmentation G) ∧
    tour (bestOrder G) ⊆ G ∪ augmentation G ∧
    ∀ H : Edges n, (∃ p, tour p ⊆ G ∪ H) → (augmentation G).card ≤ H.card := by sorry

end OMA.S_mo_458401
