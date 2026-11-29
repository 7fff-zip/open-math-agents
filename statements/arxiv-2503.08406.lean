import Mathlib

/-!
# Maximum size of a 2-resilient 3-uniform hypergraph

Source: https://arxiv.org/abs/2503.08406, Definition 1.3 and Conjecture 1.4.
The resilience hypothesis requires a maximum matching that avoids every
given set of at most two deleted vertices.
-/

namespace OMA.S_arxiv_2503_08406

def IsMatching {n : ℕ} (edges matching : Finset (Finset (Fin n))) : Prop :=
  matching ⊆ edges ∧
    ∀ e ∈ matching, ∀ f ∈ matching, e ≠ f → Disjoint e f

def HasMatchingNumber {n : ℕ} (edges : Finset (Finset (Fin n))) (s : ℕ) : Prop :=
  IsGreatest {m : ℕ | ∃ matching, IsMatching edges matching ∧ matching.card = m} s

def IsResilient {n : ℕ} (edges : Finset (Finset (Fin n))) (s : ℕ) : Prop :=
  ∀ deleted : Finset (Fin n), deleted.card ≤ 2 →
    ∃ matching, IsMatching edges matching ∧ matching.card = s ∧
      ∀ e ∈ matching, Disjoint e deleted

theorem main :
    ∀ (n s : ℕ) (edges : Finset (Finset (Fin n))),
      (∀ e ∈ edges, e.card = 3) → HasMatchingNumber edges s → IsResilient edges s →
      edges.card ≤ (3 * s + 2).choose 3 := by
  sorry

end OMA.S_arxiv_2503_08406
