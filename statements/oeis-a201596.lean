import Mathlib

/-!
# OEIS A201596: Record (maximal) gaps between prime triples (p, p+4, p+6)

Source: https://oeis.org/A201596
Credit: Sudharsan Rajendiran

A201596 lists the record (maximal) gaps between consecutive prime triples (p, p+4, p+6)
(6, 24, 30, 90, 150, ...). The entry says that this sequence suggests that maximal gaps between such
triples are `O(log^4(p))`, where `p` is the first prime of the triple where the gap starts. We
state this as: there is a constant `C` such that for every two consecutive triples starting at
`p < q`, `q - p ≤ C (log p)^4`. (Bounding all gaps this way is equivalent to bounding the record
gaps, since every gap is at most the latest preceding record gap.)

Conventions: `IsTriple p` means that all members of (p, p+4, p+6) are prime; consecutive means no
triple starts strictly between `p` and `q`.
-/

namespace OMA.S_oeis_a201596

/-- `p` starts a prime triple (p, p+4, p+6). -/
def IsTriple (p : ℕ) : Prop := p.Prime ∧ (p + 4).Prime ∧ (p + 6).Prime

theorem main :
    ∃ C : ℝ, ∀ p q : ℕ, IsTriple p → IsTriple q → p < q →
      (∀ r : ℕ, p < r → r < q → ¬ IsTriple r) →
        ((q : ℝ) - (p : ℝ)) ≤ C * Real.log (p : ℝ) ^ 4 := by
  sorry

end OMA.S_oeis_a201596
