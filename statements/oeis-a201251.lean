import Mathlib

/-!
# OEIS A201251: record gaps between prime septuplets (p, p+2, p+8, p+12, p+14, p+18, p+20)

Source: https://oeis.org/A201251
Credit: Sudharsan Rajendiran

A201251 lists the record (maximal) gaps between consecutive prime septuplets
`(p, p+2, p+8, p+12, p+14, p+18, p+20)`. The entry (by Alexei Kourbatov) states, without rigorous
proof, that the gaps between such septuplets are smaller than `0.02 (log p)^8`, where `p` is the
prime at the end of the gap; this is the precise form of the suggested `O(log^8 p)` growth of the
maximal gaps. We state: for any two septuplet starts `p < q` with no septuplet start strictly
between them, `q - p < 0.02 (log q)^8`.

Conventions: a septuplet start is `p` with `p, p+2, p+8, p+12, p+14, p+18, p+20` all prime; the
gap between consecutive septuplets is the difference of their initial primes (as in the entry's
example: the first gap is `88799 - 5639 = 83160`); `log` is the natural logarithm.
-/

namespace OMA.S_oeis_a201251

/-- `p` is the initial prime of a prime septuplet `(p, p+2, p+8, p+12, p+14, p+18, p+20)`. -/
def IsSeptStart (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ (p + 8).Prime ∧ (p + 12).Prime ∧ (p + 14).Prime ∧
    (p + 18).Prime ∧ (p + 20).Prime

theorem main :
    ∀ p q : ℕ, IsSeptStart p → IsSeptStart q → p < q →
      (∀ r : ℕ, p < r → r < q → ¬ IsSeptStart r) →
      ((q - p : ℕ) : ℝ) < 0.02 * Real.log q ^ 8 := by
  sorry

end OMA.S_oeis_a201251
