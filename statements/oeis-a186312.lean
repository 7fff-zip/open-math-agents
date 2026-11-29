import Mathlib

/-!
# OEIS A186312: Ramanujan thresholds for lower twin primes

Source: https://oeis.org/A186312

The threshold is the least integer R such that every interval (x/2, x]
with x at least R contains at least n lower twin primes. It is enough to
test integral x because the count is constant between consecutive integers.
The comparison uses the one-based lower twin prime sequence A001359.
-/

namespace OMA.S_oeis_a186312

def LowerTwinPrime (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime

noncomputable def twinPrime (n : ℕ) : ℕ := Nat.nth LowerTwinPrime (n - 1)

noncomputable def halfIntervalCount (x : ℕ) : ℕ :=
  {p : ℕ | LowerTwinPrime p ∧ x < 2 * p ∧ p ≤ x}.ncard

theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ R : ℕ, IsLeast {r | ∀ x ≥ r, n ≤ halfIntervalCount x} R ∧
        twinPrime (2 * n) < R ∧ R < twinPrime (4 * n) := by
  sorry

end OMA.S_oeis_a186312
