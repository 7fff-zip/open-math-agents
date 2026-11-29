import Mathlib

/-! MathOverflow 238558. Store each attainable sum once after processing
each list entry. The cardinality of the resulting table gives the count. -/
namespace OMA.S_mo_238558

def sums : List ℕ → Finset ℕ
  | [] => {0}
  | a :: l =>
    let s := sums l
    s ∪ s.image (a + ·)

theorem main :
    ∀ l : List ℕ,
      (∀ n : ℕ, n ∈ sums l ↔ ∃ t : List ℕ, t.Sublist l ∧ t.sum = n) ∧
      (sums l).card ≤ l.sum + 1 := by sorry

end OMA.S_mo_238558
